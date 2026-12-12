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
(declare-fun
 FStar.Algebra.CommMonoid.Equiv.CM
 (Universe Term Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@a (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@associativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@commutativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@congruence (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@eq (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@identity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@mult (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@unit (Term) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ (Universe Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@a (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@eq (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity (Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult (Universe Term Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok (Universe) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit (Universe Term Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq (Universe Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok (Universe) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.cm (Universe Term Term) Term)
; token
(declare-fun FStar.Algebra.CommMonoid.Equiv.cm@tok (Universe) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.equiv (Universe Term) Term)
; token
(declare-fun FStar.Algebra.CommMonoid.Equiv.equiv@tok (Universe) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; projectee: cm a eq -> _: a -> _: a -> a
(declare-fun Tm_arrow_456e04671393f4983d978fcadc5ce3e4 (Universe) Term)
; x: a -> FStar.Pervasives.Lemma (ensures eq.eq (mult unit x) x)
(declare-fun Tm_arrow_6c5500042885b9cc1eced46408a1056f (Term Universe Term Term Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures eq x x)
(declare-fun Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 (Term Term Universe) Term)
; x: a -> y: a -> z: a -> w: a   -> FStar.Pervasives.Lemma (requires eq.eq x z /\ eq.eq y w) (ensures eq.eq (mult x y) (mult z w))
(declare-fun Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 (Universe Term Term Term) Term)
; x: a -> y: a -> z: a   -> FStar.Pervasives.Lemma (ensures eq.eq (mult (mult x y) z) (mult x (mult y z)))
(declare-fun Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 (Term Universe Term Term) Term)
; x: a -> y: a -> FStar.Pervasives.Lemma (requires eq x y) (ensures eq y x)
(declare-fun Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd (Term Term Universe) Term)
; x: a -> y: a -> z: a -> FStar.Pervasives.Lemma (requires eq x y /\ eq y z) (ensures eq x z)
(declare-fun Tm_arrow_c50dacffbddc8b7e8983e24975dde472 (Term Term Universe) Term)
; _: a -> _: a -> a
(declare-fun Tm_arrow_d64d4275ed8e577d65d5c1671754751b (Term Universe) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; x: a -> y: a -> FStar.Pervasives.Lemma (ensures eq.eq (mult x y) (mult y x))
(declare-fun Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf (Term Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; projectee: equiv a -> _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_fab84e6afc892ca93c78ca3949230b64 (Universe) Term)
(declare-fun Tm_refine_079809d6a4568acb4adbe11585a669ef (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_08c147be678c982b4c352f75d8eec630 (Term Term Term Term) Term)
(declare-fun Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a (Term Term) Term)
(declare-fun Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b85d2a162d78f833de0a4223b666960d (Term Term Term) Term)
(declare-fun
 Tm_refine_d70b7477cee9e214d3da094d85921d96
 (Universe Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun
 Tm_refine_ed6514ea2e57229a44a63744c80130cd
 (Universe Term Term Term Term Term Term Term)
 Term)
; Discriminator definition
(define-fun is-FStar.Algebra.CommMonoid.Equiv.CM ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 189)
  (=
   __@x0
   (FStar.Algebra.CommMonoid.Equiv.CM
    (FStar.Algebra.CommMonoid.Equiv.CM_@0 __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@a __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@eq __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@unit __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@mult __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@identity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@associativity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@commutativity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@congruence __@x0)))))
; Discriminator definition
(define-fun is-FStar.Algebra.CommMonoid.Equiv.EQ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 119)
  (=
   __@x0
   (FStar.Algebra.CommMonoid.Equiv.EQ
    (FStar.Algebra.CommMonoid.Equiv.EQ_@0 __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@a __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@eq __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity __@x0)))))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_0d8512a590581c5b0293a93bac1f5357))
  :named @kick_partial_app_0d8512a590581c5b0293a93bac1f5357))
; interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
          (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u1)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
; interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u2 @x3 @x4 @x5)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
; interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
; interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u1) @x2)
              @x3)
             @x5)
            @x7))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u1) @x2)
              @x3)
             @x6)
            @x8))
          (HasType @x5 @x2)
          (HasType @x6 @x2)
          (HasType @x7 @x2)
          (HasType @x8 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8)
          (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u1 @x2 @x3 @x5 @x7 @x6 @x8 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x2) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x2) (HasType @x6 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.3))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x2) (HasType @x6 @x2) (HasType @x7 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
; interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1) (HasType @x7 @x1))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)
          (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x1 @x3 @x4 @x5 @x6 @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
; interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          (HasType @x4 @x2)
          (HasType @x5 @x2))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_b85d2a162d78f833de0a4223b666960d @x1 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x2) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
; interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
           (ApplyTT (ApplyTT @x1 @x5) @x6))
          (HasType @x4 @x2)
          (HasType @x5 @x2)
          (HasType @x6 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_08c147be678c982b4c352f75d8eec630 @x1 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x2) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x2) (HasType @x5 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
; interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x5) @x6)
          (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
; interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u1)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
; Assumption: FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
        (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
         (! (implies
           (and
            (HasType @x3 @x1)
            (HasType @x4 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0))
            (HasType @x5 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u0 @x2 @x4 @x3))
            (HasType @x6 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u0 @x2 @x4))
            (HasType @x7 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u0 @x2 @x4))
            (HasType @x8 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x4)))
           (and
            (Valid (Prims.hasEq @u0 @x1))
            (Valid (Prims.hasEq @u0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u0 @x2 @x4 @x3)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u0 @x2 @x4)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u0 @x2 @x4)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x4)))))
          :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq.2)))
       (Valid (Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))))
      :pattern ((Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
      :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq.1))
    :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq))
  :named assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq))
; Assumption: FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
         (! (implies
           (and
            (HasType @x2 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
            (HasType @x3 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u0))
            (HasType @x4 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x2 @x1 @u0))
            (HasType @x5 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x2 @x1 @u0)))
           (and
            (Valid (Prims.hasEq @u0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x2 @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x2 @x1 @u0)))))
          :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq.2)))
       (Valid (Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
      :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq.1))
    :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq))
  :named assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     189
     (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.CM))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.CM))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 119 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.EQ))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 168 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.cm))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.cm))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.equiv))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.equiv))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x10))
      (HasTypeFuel @u0 @x4 @x10)
      (HasTypeFuel @u0 @x5 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x10 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x10 @u1 @x11 @x5 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x10 @u1 @x11 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x10 @u1 @x11 @x5))
      (HasTypeFuel @u0 @x9 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x10 @x11 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11)))
    :qid data_elim_FStar.Algebra.CommMonoid.Equiv.CM))
  :named data_elim_FStar.Algebra.CommMonoid.Equiv.CM))
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x7 @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x7 @x3 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x3 @x7 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x3 @x7 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7)))
    :qid data_elim_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named data_elim_FStar.Algebra.CommMonoid.Equiv.EQ))
; data constructor typing intro
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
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
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2)
      (HasTypeFuel @u0 @x5 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x2 @u1 @x3 @x5 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x2 @u1 @x3 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x2 @u1 @x3 @x5))
      (HasTypeFuel @u0 @x9 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x5)))
     (HasTypeFuel
      @u0
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
    :qid data_typing_intro_FStar.Algebra.CommMonoid.Equiv.CM@tok))
  :named data_typing_intro_FStar.Algebra.CommMonoid.Equiv.CM@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x2 @x3 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x3 @x2 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x3 @x2 @u1)))
     (HasTypeFuel
      @u0
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
    :qid data_typing_intro_FStar.Algebra.CommMonoid.Equiv.EQ@tok))
  :named data_typing_intro_FStar.Algebra.CommMonoid.Equiv.EQ@tok))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (= 169 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
    :qid fresh_token_FStar.Algebra.CommMonoid.Equiv.cm@tok))
  :named fresh_token_FStar.Algebra.CommMonoid.Equiv.cm@tok))
; fresh token
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
    :qid fresh_token_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
  :named fresh_token_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.cm @u2 @x3 @x4))
     (and
      (is-FStar.Algebra.CommMonoid.Equiv.CM @x1)
      (= @u2 (FStar.Algebra.CommMonoid.Equiv.CM_@0 @x1))
      (= @x3 (FStar.Algebra.CommMonoid.Equiv.CM_@a @x1))
      (= @x4 (FStar.Algebra.CommMonoid.Equiv.CM_@eq @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.cm @u2 @x3 @x4)))
    :qid fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.cm))
  :named fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.cm))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.equiv @u2 @x3))
     (and
      (is-FStar.Algebra.CommMonoid.Equiv.EQ @x1)
      (= @u2 (FStar.Algebra.CommMonoid.Equiv.EQ_@0 @x1))
      (= @x3 (FStar.Algebra.CommMonoid.Equiv.EQ_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.equiv @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.equiv))
  :named fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.equiv))
; function token typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0)
     (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0))
    :qid function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
; function token typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0)
     (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0))
    :qid function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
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
; haseq for Tm_refine_079809d6a4568acb4adbe11585a669ef
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_079809d6a4568acb4adbe11585a669ef))
  :named haseqTm_refine_079809d6a4568acb4adbe11585a669ef))
; haseq for Tm_refine_08c147be678c982b4c352f75d8eec630
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_08c147be678c982b4c352f75d8eec630))
  :named haseqTm_refine_08c147be678c982b4c352f75d8eec630))
; haseq for Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1))))
    :qid haseqTm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named haseqTm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
; haseq for Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named haseqTm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_b85d2a162d78f833de0a4223b666960d
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2))))
    :qid haseqTm_refine_b85d2a162d78f833de0a4223b666960d))
  :named haseqTm_refine_b85d2a162d78f833de0a4223b666960d))
; haseq for Tm_refine_d70b7477cee9e214d3da094d85921d96
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_d70b7477cee9e214d3da094d85921d96))
  :named haseqTm_refine_d70b7477cee9e214d3da094d85921d96))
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
; haseq for Tm_refine_ed6514ea2e57229a44a63744c80130cd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named haseqTm_refine_ed6514ea2e57229a44a63744c80130cd))
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (and
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok.1))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
      (HasType (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2) (Tm_type @u0)))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok.2)))
  :named kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok))
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (and
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok.1)))
  :named kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
; kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
  :named kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
; kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
  :named kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
; kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
  :named kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
; kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
  :named kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
; kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
  :named kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
; kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
  :named kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
; kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
  :named kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
; kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
  :named kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
  :named kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (FStar.Algebra.CommMonoid.Equiv.CM_@mult @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8); use=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3)
     (FStar.Algebra.CommMonoid.Equiv.CM_@unit @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (FStar.Algebra.CommMonoid.Equiv.EQ_@eq @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@0
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@0))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@a
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x1)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@a))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@associativity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@associativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@associativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@commutativity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@commutativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@commutativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@congruence
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@congruence))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@congruence))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@eq
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x2)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@eq))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@identity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@identity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@identity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@mult
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@unit
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@0
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @u0)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@0))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@a
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x1)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@a))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@eq
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x2)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x3)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x4)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 @x6) @x7))
             @x7)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef))
  :named refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_08c147be678c982b4c352f75d8eec630 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
         (ApplyTT (ApplyTT @x2 @x3) @x4))
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
         (ApplyTT (ApplyTT @x2 @x4) @x5))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
             (ApplyTT (ApplyTT @x2 @x3) @x5)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
            (= @x6 @x1)))
          :qid refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_08c147be678c982b4c352f75d8eec630 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630))
  :named refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
            (ApplyTT (ApplyTT @x2 @x3) @x3)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 @x6) @x7))
             (ApplyTT (ApplyTT @x5 @x7) @x6))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b85d2a162d78f833de0a4223b666960d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
         (ApplyTT (ApplyTT @x2 @x3) @x4))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
             (ApplyTT (ApplyTT @x2 @x4) @x3)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
            (= @x5 @x1)))
          :qid refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b85d2a162d78f833de0a4223b666960d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d))
  :named refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
       (forall ((@x9 Term))
        (! (implies
          (and
           (HasType @x9 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 (ApplyTT (ApplyTT @x5 @x6) @x7)) @x8))
             (ApplyTT (ApplyTT @x5 @x6) (ApplyTT (ApplyTT @x5 @x7) @x8)))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
           (= @x9 @x1)))
         :qid refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96))
  :named refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
           @x5)
          @x6))
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
           @x7)
          @x8))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (forall ((@x10 Term))
         (! (implies
           (and
            (HasType @x10 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
                @x4)
               (ApplyTT (ApplyTT @x9 @x5) @x7))
              (ApplyTT (ApplyTT @x9 @x6) @x8))))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
            (= @x10 @x1)))
          :qid refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd.1))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_079809d6a4568acb4adbe11585a669ef))
  :named refinement_kinding_Tm_refine_079809d6a4568acb4adbe11585a669ef))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_08c147be678c982b4c352f75d8eec630))
  :named refinement_kinding_Tm_refine_08c147be678c982b4c352f75d8eec630))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named refinement_kinding_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named refinement_kinding_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b85d2a162d78f833de0a4223b666960d))
  :named refinement_kinding_Tm_refine_b85d2a162d78f833de0a4223b666960d))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d70b7477cee9e214d3da094d85921d96))
  :named refinement_kinding_Tm_refine_d70b7477cee9e214d3da094d85921d96))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named refinement_kinding_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
; subterm ordering
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11)))
    :qid subterm_ordering_FStar.Algebra.CommMonoid.Equiv.CM))
  :named subterm_ordering_FStar.Algebra.CommMonoid.Equiv.CM))
; subterm ordering
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7)))
    :qid subterm_ordering_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named subterm_ordering_FStar.Algebra.CommMonoid.Equiv.EQ))
; Name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
        @x3)
       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
         @x3))
      :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult.1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
; Name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2)
       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
      :pattern
       ((ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
      :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
      :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq.1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1) @x2)
     (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.cm@tok))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.cm@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0) @x1)
     (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :pattern ((ApplyTT (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0) @x1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
     (HasType
      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
      (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8); use=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
     (HasType (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
     (HasType
      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
      (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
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
(declare-fun uu___1385 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_24d46794281e517448dd9d4d4c688796))
  :named @kick_partial_app_24d46794281e517448dd9d4d4c688796))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_772332882f743a5f52239bf2092cf862))
  :named @kick_partial_app_772332882f743a5f52239bf2092cf862))
(declare-fun Tm_refine_54a0517f137dfb81c8ff885c969efeb2 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Seq.Permutation.fst(250,4-258,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_54a0517f137dfb81c8ff885c969efeb2 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_54a0517f137dfb81c8ff885c969efeb2 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_54a0517f137dfb81c8ff885c969efeb2))
  :named refinement_kinding_Tm_refine_54a0517f137dfb81c8ff885c969efeb2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Seq.Permutation.fst(250,4-258,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_54a0517f137dfb81c8ff885c969efeb2 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Seq.Permutation.fst(250,4-258,37)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x3)
         ;; def=FStar.Seq.Permutation.fst(250,4-251,32); use=FStar.Seq.Permutation.fst(250,4-258,37)
         (forall ((@x7 Term))
          (! (implies
            (HasType @x7 @x3)
            ;; def=FStar.Seq.Permutation.fst(250,26-250,57); use=FStar.Seq.Permutation.fst(250,4-258,37)
            (Valid
             ;; def=FStar.Seq.Permutation.fst(250,26-250,57); use=FStar.Seq.Permutation.fst(250,4-258,37)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
                @x4)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u2) @x3)
                   @x4)
                  @x5)
                 @x6)
                @x7))
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u2) @x3)
                  @x4)
                 @x5)
                @x7)
               @x6))))
           :qid refinement_interpretation_Tm_refine_54a0517f137dfb81c8ff885c969efeb2.2)))
        :qid refinement_interpretation_Tm_refine_54a0517f137dfb81c8ff885c969efeb2.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_54a0517f137dfb81c8ff885c969efeb2 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_54a0517f137dfb81c8ff885c969efeb2))
  :named refinement_interpretation_Tm_refine_54a0517f137dfb81c8ff885c969efeb2))
; haseq for Tm_refine_54a0517f137dfb81c8ff885c969efeb2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Seq.Permutation.fst(250,4-258,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_54a0517f137dfb81c8ff885c969efeb2 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_54a0517f137dfb81c8ff885c969efeb2 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_54a0517f137dfb81c8ff885c969efeb2))
  :named haseqTm_refine_54a0517f137dfb81c8ff885c969efeb2))









(declare-fun Tm_refine_ab78824994da9fb9b5b6f8fc84099785 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Seq.Permutation.fst(250,4-258,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_ab78824994da9fb9b5b6f8fc84099785 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_ab78824994da9fb9b5b6f8fc84099785 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ab78824994da9fb9b5b6f8fc84099785))
  :named refinement_kinding_Tm_refine_ab78824994da9fb9b5b6f8fc84099785))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Seq.Permutation.fst(250,4-258,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ab78824994da9fb9b5b6f8fc84099785 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Seq.Permutation.fst(250,4-258,37)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x3)
         ;; def=FStar.Seq.Permutation.fst(253,4-255,72); use=FStar.Seq.Permutation.fst(250,4-258,37)
         (forall ((@x7 Term) (@x8 Term))
          (! (implies
            (and (HasType @x7 @x3) (HasType @x8 @x3))
            ;; def=FStar.Seq.Permutation.fst(253,28-253,81); use=FStar.Seq.Permutation.fst(250,4-258,37)
            (Valid
             ;; def=FStar.Seq.Permutation.fst(253,28-253,81); use=FStar.Seq.Permutation.fst(250,4-258,37)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
                @x4)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u2) @x3)
                   @x4)
                  @x5)
                 @x6)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u2) @x3)
                    @x4)
                   @x5)
                  @x7)
                 @x8)))
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u2) @x3)
                  @x4)
                 @x5)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u2) @x3)
                    @x4)
                   @x5)
                  @x6)
                 @x7))
               @x8))))
           :qid refinement_interpretation_Tm_refine_ab78824994da9fb9b5b6f8fc84099785.2)))
        :qid refinement_interpretation_Tm_refine_ab78824994da9fb9b5b6f8fc84099785.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ab78824994da9fb9b5b6f8fc84099785 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ab78824994da9fb9b5b6f8fc84099785))
  :named refinement_interpretation_Tm_refine_ab78824994da9fb9b5b6f8fc84099785))
; haseq for Tm_refine_ab78824994da9fb9b5b6f8fc84099785
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Seq.Permutation.fst(250,4-258,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ab78824994da9fb9b5b6f8fc84099785 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_ab78824994da9fb9b5b6f8fc84099785 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_ab78824994da9fb9b5b6f8fc84099785))
  :named haseqTm_refine_ab78824994da9fb9b5b6f8fc84099785))








(declare-fun Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Seq.Permutation.fst(250,4-258,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc))
  :named refinement_kinding_Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Seq.Permutation.fst(250,4-258,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Seq.Permutation.fst(250,4-258,37)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x3)
         ;; def=FStar.Seq.Permutation.fst(257,24-257,49); use=FStar.Seq.Permutation.fst(250,4-258,37)
         (Valid
          ;; def=FStar.Seq.Permutation.fst(257,24-257,49); use=FStar.Seq.Permutation.fst(250,4-258,37)
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u2) @x3)
                @x4)
               @x5)
              @x6)
             (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u2 @x3 @x4 @x5)))
           @x6)))
        :qid refinement_interpretation_Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc))
  :named refinement_interpretation_Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc))
; haseq for Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Seq.Permutation.fst(250,4-258,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_1d7a90658cd56c8d27967bae98cfb2fc))
  :named haseqTm_refine_1d7a90658cd56c8d27967bae98cfb2fc))

















; Encoding query formula : forall (a: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv a)
;   (m: FStar.Algebra.CommMonoid.Equiv.cm a eq).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (x: a) (y: a). {:pattern m.mult x y} eq.eq (m.mult x y) (m.mult y x)) /\
;         (forall (x: a) (y: a) (z: a). {:pattern m.mult x (m.mult y z)}
;             eq.eq (m.mult x (m.mult y z)) (m.mult (m.mult x y) z)) /\
;         (forall (x: a). {:pattern m.mult x m.unit} eq.eq (m.mult x m.unit) x) ==>
;         p pure_result) ==>
;     (forall (b: Prims.squash (forall (x: a) (y: a). eq.eq (m.mult x y) (m.mult y x)))
;         (any_result: Prims.squash (forall (x: a) (y: a). eq.eq (m.mult x y) (m.mult y x)))
;         (b:
;         Prims.squash (forall (x: a) (y: a) (z: a).
;               eq.eq (m.mult x (m.mult y z)) (m.mult (m.mult x y) z)))
;         (any_result:
;         Prims.squash (forall (x: a) (y: a) (z: a).
;               eq.eq (m.mult x (m.mult y z)) (m.mult (m.mult x y) z)))
;         (b: Prims.squash (forall (x: a). eq.eq (m.mult x m.unit) x))
;         (any_result: Prims.squash (forall (x: a). eq.eq (m.mult x m.unit) x)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elim_monoid_laws’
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
       (HasType @x0 (Tm_type uu___1385))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___1385 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___1385 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(250,4-258,37)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Seq.Permutation.fst(246,10-246,78); use=FStar.Seq.Permutation.fst(250,4-258,37)
              (forall ((@x5 Term) (@x6 Term))
               (! (implies
                 (and (HasType @x5 @x0) (HasType @x6 @x0))
                 ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(250,4-258,37)
                 (or
                  label_2
                  ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(250,4-258,37)
                  (Valid
                   ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(250,4-258,37)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1385)
                       @x0)
                      @x1)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1385)
                          @x0)
                         @x1)
                        @x2)
                       @x5)
                      @x6))
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1385)
                         @x0)
                        @x1)
                       @x2)
                      @x6)
                     @x5)))))
                :pattern
                 ((ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1385)
                       @x0)
                      @x1)
                     @x2)
                    @x5)
                   @x6))
                :qid @query.3))
              ;; def=FStar.Seq.Permutation.fst(247,10-247,113); use=FStar.Seq.Permutation.fst(250,4-258,37)
              (forall ((@x5 Term) (@x6 Term) (@x7 Term))
               (! (implies
                 (and (HasType @x5 @x0) (HasType @x6 @x0) (HasType @x7 @x0))
                 ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(250,4-258,37)
                 (or
                  label_3
                  ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(250,4-258,37)
                  (Valid
                   ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(250,4-258,37)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1385)
                       @x0)
                      @x1)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1385)
                          @x0)
                         @x1)
                        @x2)
                       @x5)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1385)
                           @x0)
                          @x1)
                         @x2)
                        @x6)
                       @x7)))
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1385)
                         @x0)
                        @x1)
                       @x2)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1385)
                           @x0)
                          @x1)
                         @x2)
                        @x5)
                       @x6))
                     @x7)))))
                :pattern
                 ((ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1385)
                       @x0)
                      @x1)
                     @x2)
                    @x5)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1385)
                        @x0)
                       @x1)
                      @x2)
                     @x6)
                    @x7)))
                :qid @query.4))
              ;; def=FStar.Seq.Permutation.fst(248,10-248,75); use=FStar.Seq.Permutation.fst(250,4-258,37)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 @x0)
                 ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(250,4-258,37)
                 (or
                  label_4
                  ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(250,4-258,37)
                  (Valid
                   ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(250,4-258,37)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1385)
                       @x0)
                      @x1)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1385)
                          @x0)
                         @x1)
                        @x2)
                       @x5)
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit uu___1385 @x0 @x1 @x2)))
                    @x5))))
                :pattern
                 ((ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1385)
                       @x0)
                      @x1)
                     @x2)
                    @x5)
                   (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit uu___1385 @x0 @x1 @x2)))
                :qid @query.5)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(250,4-258,37)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(250,4-258,37)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(250,4-258,37)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(250,4-258,37)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(250,4-258,37)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_54a0517f137dfb81c8ff885c969efeb2 uu___1385 @x0 @x1 @x2))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(250,4-258,37)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_54a0517f137dfb81c8ff885c969efeb2 uu___1385 @x0 @x1 @x2))
               ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(250,4-258,37)
               (forall ((@x6 Term))
                (! (implies
                  (HasType @x6 (Tm_refine_ab78824994da9fb9b5b6f8fc84099785 uu___1385 @x0 @x1 @x2))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(250,4-258,37)
                  (forall ((@x7 Term))
                   (! (implies
                     (HasType @x7 (Tm_refine_ab78824994da9fb9b5b6f8fc84099785 uu___1385 @x0 @x1 @x2))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(250,4-258,37)
                     (forall ((@x8 Term))
                      (! (implies
                        (HasType
                         @x8
                         (Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc uu___1385 @x0 @x1 @x2))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(250,4-258,37)
                        (forall ((@x9 Term))
                         (! (implies
                           (HasType
                            @x9
                            (Tm_refine_1d7a90658cd56c8d27967bae98cfb2fc uu___1385 @x0 @x1 @x2))
                           ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Permutation.fst(250,4-258,37)
                           (Valid
                            ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Permutation.fst(250,4-258,37)
                            (ApplyTT @x3 @x9)))
                          :qid @query.11)))
                       :qid @query.10)))
                    :qid @query.9)))
                 :qid @query.8)))
              :qid @query.7)))
           :qid @query.6)))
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

; QUERY ID: (FStar.Seq.Permutation.elim_monoid_laws, 1)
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
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Permutation.foldm_snoc (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.foldr_snoc (Universe Universe Term Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.Seq.Properties.foldr_snoc.fuel_instrumented
 (Fuel Universe Universe Term Term Term Term Term)
 Term)
(declare-fun FStar.Seq.Properties.snoc (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.split (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.un_snoc (Universe Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Addition@tok () Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
; _: 'a -> _: 'b -> 'b
(declare-fun Tm_arrow_074099188c180d8cce8e7f9a880a4b74 (Term Term Universe Universe) Term)
; _: int -> _: int -> int
(declare-fun Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 () Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_5d9696350a157477e21b91be2606dfff (Universe Term) Term)
(declare-fun Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d (Universe Term Term) Term)
(declare-fun Tm_refine_9a97b1e6b8592dc7d674835070a48bbc (Universe Term Term Term) Term)
(declare-fun Tm_refine_b372a24d89856fd2323cc7a66e574377 (Universe Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (FStar.Seq.Properties.foldr_snoc.fuel_instrumented MaxFuel @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :pattern ((FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid @fuel_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named @fuel_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (FStar.Seq.Properties.foldr_snoc.fuel_instrumented ZFuel @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :pattern
     ((FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid @fuel_irrelevance_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.int_plus_cm; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Addition@tok))
  :named @kick_partial_app_e6040789326ec4b020bc6baa631c67f4))
; interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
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
; Equation for FStar.Seq.Permutation.foldm_snoc
;;; Fact-ids: Name FStar.Seq.Permutation.foldm_snoc; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(72,4-72,14); use=FStar.Seq.Permutation.fsti(72,4-72,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4)
     (FStar.Seq.Properties.foldr_snoc
      @u0
      @u0
      @x1
      @x1
      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
      @x4
      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Seq.Permutation.foldm_snoc))
  :named equation_FStar.Seq.Permutation.foldm_snoc))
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
; Equation for FStar.Seq.Properties.un_snoc
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,4-365,11); use=FStar.Seq.Properties.fsti(365,4-365,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Properties.un_snoc @u0 @x1 @x2)
     (let
       ((@lb3
         (FStar.Seq.Properties.split
          @u0
          @x1
          @x2
          (Prims.op_Subtraction (FStar.Seq.Base.length @u0 @x1 @x2) (BoxInt 1)))))
      (FStar.Pervasives.Native.Mktuple2
       @u0
       @u0
       (FStar.Seq.Base.seq @u0 @x1)
       @x1
       (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)
       (FStar.Seq.Base.index @u0 @x1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb3) (BoxInt 0)))))
    :pattern ((FStar.Seq.Properties.un_snoc @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.un_snoc))
  :named equation_FStar.Seq.Properties.un_snoc))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for fuel-instrumented recursive function: FStar.Seq.Properties.foldr_snoc
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x4 @x3 @u2 @u1))
      (HasType @x6 (FStar.Seq.Base.seq @u2 @x4))
      (HasType @x7 @x3))
     (=
      (FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (let ((@lb8 (Prims.op_Equality Prims.int (FStar.Seq.Base.length @u2 @x4 @x6) (BoxInt 0))))
       (ite
        (= @lb8 (BoxBool true))
        @x7
        (let ((@lb9 (FStar.Seq.Properties.un_snoc @u2 @x4 @x6)))
         (ApplyTT
          (ApplyTT @x5 (FStar.Pervasives.Native.Mktuple2_@_2 @lb9))
          (FStar.Seq.Properties.foldr_snoc.fuel_instrumented
           @u0
           @u1
           @u2
           @x3
           @x4
           @x5
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb9)
           @x7)))))))
    :weight 0
    :pattern
     ((FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_with_fuel_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named equation_with_fuel_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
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
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
; haseq for Tm_refine_5d9696350a157477e21b91be2606dfff
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Properties.fsti(365,22-365,46)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1))))
    :qid haseqTm_refine_5d9696350a157477e21b91be2606dfff))
  :named haseqTm_refine_5d9696350a157477e21b91be2606dfff))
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
; haseq for Tm_refine_9a97b1e6b8592dc7d674835070a48bbc
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(585,2-585,36); use=FStar.Seq.Properties.fsti(585,2-585,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9a97b1e6b8592dc7d674835070a48bbc))
  :named haseqTm_refine_9a97b1e6b8592dc7d674835070a48bbc))
; haseq for Tm_refine_b372a24d89856fd2323cc7a66e574377
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Properties.fsti(365,53-365,95)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2 @u0 @u0 (FStar.Seq.Base.seq @u0 @x2) @x2))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2))))
    :qid haseqTm_refine_b372a24d89856fd2323cc7a66e574377))
  :named haseqTm_refine_b372a24d89856fd2323cc7a66e574377))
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
; kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
  :named kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
; kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (HasType Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 (Tm_type U_zero))
  :named kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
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
; Lemma: FStar.Seq.Properties.snoc_slice_index
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(588,11-588,64); use=FStar.Seq.Properties.fsti(588,11-588,64)
     (=
      (FStar.Seq.Properties.snoc
       @u0
       @x1
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)
       (FStar.Seq.Base.index @u0 @x1 @x2 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 (Prims.op_Addition @x4 (BoxInt 1)))))
    :pattern
     ((FStar.Seq.Properties.snoc
       @u0
       @x1
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)
       (FStar.Seq.Base.index @u0 @x1 @x2 @x4)))
    :qid lemma_FStar.Seq.Properties.snoc_slice_index))
  :named lemma_FStar.Seq.Properties.snoc_slice_index))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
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
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Properties.fsti(365,22-365,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5d9696350a157477e21b91be2606dfff @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Properties.fsti(365,31-365,44)
      (not (= (FStar.Seq.Base.length @u2 @x3 @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5d9696350a157477e21b91be2606dfff @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_5d9696350a157477e21b91be2606dfff))
  :named refinement_interpretation_Tm_refine_5d9696350a157477e21b91be2606dfff))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(585,2-585,36); use=FStar.Seq.Properties.fsti(585,2-585,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(585,11-585,17); use=FStar.Seq.Properties.fsti(585,11-585,17)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(585,21-585,33); use=FStar.Seq.Properties.fsti(585,21-585,33)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
  :named refinement_interpretation_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Properties.fsti(365,53-365,95)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u2 (FStar.Seq.Base.seq @u2 @x4) @x4))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Properties.fsti(365,68-365,93)
      (=
       @x3
       (FStar.Seq.Properties.snoc
        @u2
        @x4
        (FStar.Pervasives.Native.fst @u2 @u2 (FStar.Seq.Base.seq @u2 @x4) @x4 @x1)
        (FStar.Pervasives.Native.snd @u2 @u2 (FStar.Seq.Base.seq @u2 @x4) @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b372a24d89856fd2323cc7a66e574377))
  :named refinement_interpretation_Tm_refine_b372a24d89856fd2323cc7a66e574377))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Properties.fsti(365,22-365,46)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_5d9696350a157477e21b91be2606dfff))
  :named refinement_kinding_Tm_refine_5d9696350a157477e21b91be2606dfff))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named refinement_kinding_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(585,2-585,36); use=FStar.Seq.Properties.fsti(585,2-585,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
  :named refinement_kinding_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Properties.fsti(365,53-365,95)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2) (Tm_type (U_max @u0 @u0)))
    :pattern
     ((HasType (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_b372a24d89856fd2323cc7a66e574377))
  :named refinement_kinding_Tm_refine_b372a24d89856fd2323cc7a66e574377))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x4 @x3 @u2 @u1))
      (HasType @x6 (FStar.Seq.Base.seq @u2 @x4))
      (HasType @x7 @x3))
     (HasType
      (FStar.Seq.Properties.foldr_snoc.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      @x3))
    :pattern ((FStar.Seq.Properties.foldr_snoc.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid token_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named token_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; Name-token correspondence
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1) (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1))
    :qid token_correspondence_Prims.op_Addition))
  :named token_correspondence_Prims.op_Addition))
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
;;; Fact-ids: Name FStar.Seq.Permutation.foldm_snoc; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(72,4-72,14); use=FStar.Seq.Permutation.fsti(72,4-72,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Permutation.foldm_snoc))
  :named typing_FStar.Seq.Permutation.foldm_snoc))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x3 @x2 @u1 @u0))
      (HasType @x5 (FStar.Seq.Base.seq @u1 @x3))
      (HasType @x6 @x2))
     (HasType (FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6) @x2))
    :pattern ((FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Seq.Properties.foldr_snoc))
  :named typing_FStar.Seq.Properties.foldr_snoc))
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
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,4-365,11); use=FStar.Seq.Properties.fsti(365,4-365,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1)))
     (HasType
      (FStar.Seq.Properties.un_snoc @u0 @x1 @x2)
      (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x2 @x1)))
    :pattern ((FStar.Seq.Properties.un_snoc @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.un_snoc))
  :named typing_FStar.Seq.Properties.un_snoc))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
(declare-fun uu___596 () Universe)
; a : Type (Type)
(declare-fun x_a918c65fa73c1607fca32132b5db6077_1 () Term)
; binder_x_a918c65fa73c1607fca32132b5db6077_1
;;; Fact-ids: 
(assert
 (! (HasType x_a918c65fa73c1607fca32132b5db6077_1 (Tm_type uu___596))
  :named binder_x_a918c65fa73c1607fca32132b5db6077_1))
; eq : FStar.Algebra.CommMonoid.Equiv.equiv a (FStar.Algebra.CommMonoid.Equiv.equiv a)
(declare-fun x_36462a72b6a2c57fd3fe5d511f259deb_2 () Term)
; binder_x_36462a72b6a2c57fd3fe5d511f259deb_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_36462a72b6a2c57fd3fe5d511f259deb_2
   (FStar.Algebra.CommMonoid.Equiv.equiv uu___596 x_a918c65fa73c1607fca32132b5db6077_1))
  :named binder_x_36462a72b6a2c57fd3fe5d511f259deb_2))
; m : FStar.Algebra.CommMonoid.Equiv.cm a eq (FStar.Algebra.CommMonoid.Equiv.cm a eq)
(declare-fun x_d7f1956899e00f5aba0bb342e863a37e_3 () Term)
; binder_x_d7f1956899e00f5aba0bb342e863a37e_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_d7f1956899e00f5aba0bb342e863a37e_3
   (FStar.Algebra.CommMonoid.Equiv.cm
    uu___596
    x_a918c65fa73c1607fca32132b5db6077_1
    x_36462a72b6a2c57fd3fe5d511f259deb_2))
  :named binder_x_d7f1956899e00f5aba0bb342e863a37e_3))
; s : FStar.Seq.Base.seq a (FStar.Seq.Base.seq a)
(declare-fun x_101891e2bd329c5eca37aef04521e577_4 () Term)
; binder_x_101891e2bd329c5eca37aef04521e577_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_101891e2bd329c5eca37aef04521e577_4
   (FStar.Seq.Base.seq uu___596 x_a918c65fa73c1607fca32132b5db6077_1))
  :named binder_x_101891e2bd329c5eca37aef04521e577_4))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Seq.Permutation.foldm_snoc_unit_seq (Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Seq.Permutation.foldm_snoc_unit_seq@tok (Universe) Term)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_41ee16289fb0c6d8986ba2df6a8f077f (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(264,4-269,35)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_41ee16289fb0c6d8986ba2df6a8f077f @u0) (Tm_type (U_max @u0 @u0)))
    :pattern ((HasType (Tm_refine_41ee16289fb0c6d8986ba2df6a8f077f @u0) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_41ee16289fb0c6d8986ba2df6a8f077f))
  :named refinement_kinding_Tm_refine_41ee16289fb0c6d8986ba2df6a8f077f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(264,4-269,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_41ee16289fb0c6d8986ba2df6a8f077f @u2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        @u2
        @u2
        (FStar.Seq.Base.seq @u2 x_a918c65fa73c1607fca32132b5db6077_1)
        x_a918c65fa73c1607fca32132b5db6077_1))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Permutation.fst(264,4-269,35)
      (=
       x_101891e2bd329c5eca37aef04521e577_4
       (FStar.Seq.Properties.snoc
        @u2
        x_a918c65fa73c1607fca32132b5db6077_1
        (FStar.Pervasives.Native.fst
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_a918c65fa73c1607fca32132b5db6077_1)
         x_a918c65fa73c1607fca32132b5db6077_1
         @x1)
        (FStar.Pervasives.Native.snd
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_a918c65fa73c1607fca32132b5db6077_1)
         x_a918c65fa73c1607fca32132b5db6077_1
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_41ee16289fb0c6d8986ba2df6a8f077f @u2)))
    :qid refinement_interpretation_Tm_refine_41ee16289fb0c6d8986ba2df6a8f077f))
  :named refinement_interpretation_Tm_refine_41ee16289fb0c6d8986ba2df6a8f077f))
; haseq for Tm_refine_41ee16289fb0c6d8986ba2df6a8f077f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(264,4-269,35)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_41ee16289fb0c6d8986ba2df6a8f077f @u0)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2
        @u0
        @u0
        (FStar.Seq.Base.seq @u0 x_a918c65fa73c1607fca32132b5db6077_1)
        x_a918c65fa73c1607fca32132b5db6077_1))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_41ee16289fb0c6d8986ba2df6a8f077f @u0))))
    :qid haseqTm_refine_41ee16289fb0c6d8986ba2df6a8f077f))
  :named haseqTm_refine_41ee16289fb0c6d8986ba2df6a8f077f))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_77a3a7b8d631dfe16d7bfe4201c2e0f1))
  :named @kick_partial_app_77a3a7b8d631dfe16d7bfe4201c2e0f1))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_38d92bfb0f0f24cbe6543557dae137dd))
  :named @kick_partial_app_38d92bfb0f0f24cbe6543557dae137dd))
























; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.Seq.Base.equal s (FStar.Seq.Base.create (FStar.Seq.Base.length s) m.unit) /\
;   (forall (pure_result: Prims.unit).
;       eq.eq (FStar.Seq.Permutation.foldm_snoc m s) m.unit ==> p pure_result) ==>
;   (forall (pure_result: Prims.unit).
;       (forall (x: a). {:pattern eq.eq x x} eq.eq x x) /\
;       (forall (x: a) (y: a). {:pattern eq.eq x y} eq.eq x y ==> eq.eq y x) /\
;       (forall (x: a) (y: a) (z: a). {:pattern eq.eq x y; eq.eq y z}
;           eq.eq x y /\ eq.eq y z ==> eq.eq x z) ==>
;       (forall (pure_result: Prims.unit).
;           (forall (x: a) (y: a). {:pattern m.mult x y} eq.eq (m.mult x y) (m.mult y x)) /\
;           (forall (x: a) (y: a) (z: a). {:pattern m.mult x (m.mult y z)}
;               eq.eq (m.mult x (m.mult y z)) (m.mult (m.mult x y) z)) /\
;           (forall (x: a). {:pattern m.mult x m.unit} eq.eq (m.mult x m.unit) x) ==>
;           (forall (k: Prims.pure_post Prims.unit).
;               (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;               (FStar.Seq.Base.length s = 0 == true ==>
;                 (forall (any_result: Prims.unit). k any_result)) /\
;               (~(FStar.Seq.Base.length s = 0 = true) ==>
;                 (forall (b: Prims.bool).
;                     FStar.Seq.Base.length s = 0 == b ==>
;                     FStar.Seq.Base.length s <> 0 /\
;                     (forall (any_result: FStar.Seq.Base.seq a).
;                         s == any_result ==>
;                         (forall (any_result:
;                             r:
;                             (FStar.Seq.Base.seq a & a)
;                               { s ==
;                                 FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                                   (FStar.Pervasives.Native.snd r) }).
;                             FStar.Seq.Properties.un_snoc s == any_result ==>
;                             (forall (b: FStar.Seq.Base.seq a) (b: a).
;                                 any_result == (b, b) ==>
;                                 FStar.Seq.Base.length b << FStar.Seq.Base.length s /\
;                                 (forall (any_result: FStar.Seq.Base.seq a).
;                                     b == any_result ==>
;                                     FStar.Seq.Base.equal b
;                                       (FStar.Seq.Base.create (FStar.Seq.Base.length b) m.unit) /\
;                                     (forall (pure_result: Prims.unit).
;                                         eq.eq (FStar.Seq.Permutation.foldm_snoc m b) m.unit ==>
;                                         k pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec foldm_snoc_unit_seq’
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
   ;; def=FStar.Seq.Permutation.fst(264,4-269,35); use=FStar.Seq.Permutation.fst(264,4-269,35)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.Seq.Permutation.fst(261,20-261,66); use=FStar.Seq.Permutation.fst(264,4-269,35)
       (Valid
        ;; def=FStar.Seq.Permutation.fst(261,20-261,66); use=FStar.Seq.Permutation.fst(264,4-269,35)
        (FStar.Seq.Base.equal
         uu___596
         x_a918c65fa73c1607fca32132b5db6077_1
         x_101891e2bd329c5eca37aef04521e577_4
         (FStar.Seq.Base.create
          uu___596
          x_a918c65fa73c1607fca32132b5db6077_1
          (FStar.Seq.Base.length
           uu___596
           x_a918c65fa73c1607fca32132b5db6077_1
           x_101891e2bd329c5eca37aef04521e577_4)
          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit
           uu___596
           x_a918c65fa73c1607fca32132b5db6077_1
           x_36462a72b6a2c57fd3fe5d511f259deb_2
           x_d7f1956899e00f5aba0bb342e863a37e_3))))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(264,4-269,35)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Seq.Permutation.fst(262,19-262,48); use=FStar.Seq.Permutation.fst(264,4-269,35)
           (or
            label_2
            ;; def=FStar.Seq.Permutation.fst(262,19-262,48); use=FStar.Seq.Permutation.fst(264,4-269,35)
            (Valid
             ;; def=FStar.Seq.Permutation.fst(262,19-262,48); use=FStar.Seq.Permutation.fst(264,4-269,35)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                 x_a918c65fa73c1607fca32132b5db6077_1)
                x_36462a72b6a2c57fd3fe5d511f259deb_2)
               (FStar.Seq.Permutation.foldm_snoc
                uu___596
                x_a918c65fa73c1607fca32132b5db6077_1
                x_36462a72b6a2c57fd3fe5d511f259deb_2
                x_d7f1956899e00f5aba0bb342e863a37e_3
                x_101891e2bd329c5eca37aef04521e577_4))
              (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit
               uu___596
               x_a918c65fa73c1607fca32132b5db6077_1
               x_36462a72b6a2c57fd3fe5d511f259deb_2
               x_d7f1956899e00f5aba0bb342e863a37e_3)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(264,4-269,35)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(264,4-269,35)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(264,4-269,35)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(264,4-269,35)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(264,7-264,19)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.unit)
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,10-30,57); use=FStar.Seq.Permutation.fst(264,7-264,19)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 x_a918c65fa73c1607fca32132b5db6077_1)
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,45-30,56); use=FStar.Seq.Permutation.fst(264,7-264,19)
             (Valid
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,45-30,56); use=FStar.Seq.Permutation.fst(264,7-264,19)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                  x_a918c65fa73c1607fca32132b5db6077_1)
                 x_36462a72b6a2c57fd3fe5d511f259deb_2)
                @x2)
               @x2)))
            :pattern
             ((ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                  x_a918c65fa73c1607fca32132b5db6077_1)
                 x_36462a72b6a2c57fd3fe5d511f259deb_2)
                @x2)
               @x2))
            :qid @query.3))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,10-31,75); use=FStar.Seq.Permutation.fst(264,7-264,19)
          (forall ((@x2 Term) (@x3 Term))
           (! (implies
             (and
              (HasType @x2 x_a918c65fa73c1607fca32132b5db6077_1)
              (HasType @x3 x_a918c65fa73c1607fca32132b5db6077_1)
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,47-31,58); use=FStar.Seq.Permutation.fst(264,7-264,19)
              (Valid
               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,47-31,58); use=FStar.Seq.Permutation.fst(264,7-264,19)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                   x_a918c65fa73c1607fca32132b5db6077_1)
                  x_36462a72b6a2c57fd3fe5d511f259deb_2)
                 @x2)
                @x3)))
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,63-31,74); use=FStar.Seq.Permutation.fst(264,7-264,19)
             (Valid
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,63-31,74); use=FStar.Seq.Permutation.fst(264,7-264,19)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                  x_a918c65fa73c1607fca32132b5db6077_1)
                 x_36462a72b6a2c57fd3fe5d511f259deb_2)
                @x3)
               @x2)))
            :pattern
             ((ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                  x_a918c65fa73c1607fca32132b5db6077_1)
                 x_36462a72b6a2c57fd3fe5d511f259deb_2)
                @x2)
               @x3))
            :qid @query.4))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,10-32,101); use=FStar.Seq.Permutation.fst(264,7-264,19)
          (forall ((@x2 Term) (@x3 Term) (@x4 Term))
           (! (implies
             (and
              (HasType @x2 x_a918c65fa73c1607fca32132b5db6077_1)
              (HasType @x3 x_a918c65fa73c1607fca32132b5db6077_1)
              (HasType @x4 x_a918c65fa73c1607fca32132b5db6077_1)
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,57-32,68); use=FStar.Seq.Permutation.fst(264,7-264,19)
              (Valid
               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,57-32,68); use=FStar.Seq.Permutation.fst(264,7-264,19)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                   x_a918c65fa73c1607fca32132b5db6077_1)
                  x_36462a72b6a2c57fd3fe5d511f259deb_2)
                 @x2)
                @x3))
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,72-32,83); use=FStar.Seq.Permutation.fst(264,7-264,19)
              (Valid
               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,72-32,83); use=FStar.Seq.Permutation.fst(264,7-264,19)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                   x_a918c65fa73c1607fca32132b5db6077_1)
                  x_36462a72b6a2c57fd3fe5d511f259deb_2)
                 @x3)
                @x4)))
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,89-32,100); use=FStar.Seq.Permutation.fst(264,7-264,19)
             (Valid
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,89-32,100); use=FStar.Seq.Permutation.fst(264,7-264,19)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                  x_a918c65fa73c1607fca32132b5db6077_1)
                 x_36462a72b6a2c57fd3fe5d511f259deb_2)
                @x2)
               @x4)))
            :pattern
             ((ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                  x_a918c65fa73c1607fca32132b5db6077_1)
                 x_36462a72b6a2c57fd3fe5d511f259deb_2)
                @x2)
               @x3)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                  x_a918c65fa73c1607fca32132b5db6077_1)
                 x_36462a72b6a2c57fd3fe5d511f259deb_2)
                @x3)
               @x4))
            :qid @query.5)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(265,4-265,20)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=FStar.Seq.Permutation.fst(246,10-246,78); use=FStar.Seq.Permutation.fst(265,4-265,20)
             (forall ((@x3 Term) (@x4 Term))
              (! (implies
                (and
                 (HasType @x3 x_a918c65fa73c1607fca32132b5db6077_1)
                 (HasType @x4 x_a918c65fa73c1607fca32132b5db6077_1))
                ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(265,4-265,20)
                (Valid
                 ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(265,4-265,20)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                     x_a918c65fa73c1607fca32132b5db6077_1)
                    x_36462a72b6a2c57fd3fe5d511f259deb_2)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___596)
                        x_a918c65fa73c1607fca32132b5db6077_1)
                       x_36462a72b6a2c57fd3fe5d511f259deb_2)
                      x_d7f1956899e00f5aba0bb342e863a37e_3)
                     @x3)
                    @x4))
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___596)
                       x_a918c65fa73c1607fca32132b5db6077_1)
                      x_36462a72b6a2c57fd3fe5d511f259deb_2)
                     x_d7f1956899e00f5aba0bb342e863a37e_3)
                    @x4)
                   @x3))))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___596)
                      x_a918c65fa73c1607fca32132b5db6077_1)
                     x_36462a72b6a2c57fd3fe5d511f259deb_2)
                    x_d7f1956899e00f5aba0bb342e863a37e_3)
                   @x3)
                  @x4))
               :qid @query.7))
             ;; def=FStar.Seq.Permutation.fst(247,10-247,113); use=FStar.Seq.Permutation.fst(265,4-265,20)
             (forall ((@x3 Term) (@x4 Term) (@x5 Term))
              (! (implies
                (and
                 (HasType @x3 x_a918c65fa73c1607fca32132b5db6077_1)
                 (HasType @x4 x_a918c65fa73c1607fca32132b5db6077_1)
                 (HasType @x5 x_a918c65fa73c1607fca32132b5db6077_1))
                ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(265,4-265,20)
                (Valid
                 ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(265,4-265,20)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                     x_a918c65fa73c1607fca32132b5db6077_1)
                    x_36462a72b6a2c57fd3fe5d511f259deb_2)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___596)
                        x_a918c65fa73c1607fca32132b5db6077_1)
                       x_36462a72b6a2c57fd3fe5d511f259deb_2)
                      x_d7f1956899e00f5aba0bb342e863a37e_3)
                     @x3)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___596)
                         x_a918c65fa73c1607fca32132b5db6077_1)
                        x_36462a72b6a2c57fd3fe5d511f259deb_2)
                       x_d7f1956899e00f5aba0bb342e863a37e_3)
                      @x4)
                     @x5)))
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___596)
                       x_a918c65fa73c1607fca32132b5db6077_1)
                      x_36462a72b6a2c57fd3fe5d511f259deb_2)
                     x_d7f1956899e00f5aba0bb342e863a37e_3)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___596)
                         x_a918c65fa73c1607fca32132b5db6077_1)
                        x_36462a72b6a2c57fd3fe5d511f259deb_2)
                       x_d7f1956899e00f5aba0bb342e863a37e_3)
                      @x3)
                     @x4))
                   @x5))))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___596)
                      x_a918c65fa73c1607fca32132b5db6077_1)
                     x_36462a72b6a2c57fd3fe5d511f259deb_2)
                    x_d7f1956899e00f5aba0bb342e863a37e_3)
                   @x3)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___596)
                       x_a918c65fa73c1607fca32132b5db6077_1)
                      x_36462a72b6a2c57fd3fe5d511f259deb_2)
                     x_d7f1956899e00f5aba0bb342e863a37e_3)
                    @x4)
                   @x5)))
               :qid @query.8))
             ;; def=FStar.Seq.Permutation.fst(248,10-248,75); use=FStar.Seq.Permutation.fst(265,4-265,20)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 x_a918c65fa73c1607fca32132b5db6077_1)
                ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(265,4-265,20)
                (Valid
                 ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(265,4-265,20)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___596)
                     x_a918c65fa73c1607fca32132b5db6077_1)
                    x_36462a72b6a2c57fd3fe5d511f259deb_2)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___596)
                        x_a918c65fa73c1607fca32132b5db6077_1)
                       x_36462a72b6a2c57fd3fe5d511f259deb_2)
                      x_d7f1956899e00f5aba0bb342e863a37e_3)
                     @x3)
                    (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit
                     uu___596
                     x_a918c65fa73c1607fca32132b5db6077_1
                     x_36462a72b6a2c57fd3fe5d511f259deb_2
                     x_d7f1956899e00f5aba0bb342e863a37e_3)))
                  @x3)))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___596)
                      x_a918c65fa73c1607fca32132b5db6077_1)
                     x_36462a72b6a2c57fd3fe5d511f259deb_2)
                    x_d7f1956899e00f5aba0bb342e863a37e_3)
                   @x3)
                  (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit
                   uu___596
                   x_a918c65fa73c1607fca32132b5db6077_1
                   x_36462a72b6a2c57fd3fe5d511f259deb_2
                   x_d7f1956899e00f5aba0bb342e863a37e_3)))
               :qid @query.9)))
            ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Permutation.fst(264,4-269,35)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Permutation.fst(264,4-269,35)
                (forall ((@x4 Term))
                 (! (implies
                   ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Permutation.fst(264,4-269,35)
                   (Valid
                    ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Permutation.fst(264,4-269,35)
                    (ApplyTT @x0 @x4))
                   ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(264,4-269,35)
                   (Valid
                    ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(264,4-269,35)
                    (ApplyTT @x3 @x4)))
                  :weight 0
                  :pattern ((ApplyTT @x3 @x4))
                  :qid @query.11)))
               ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Permutation.fst(264,4-269,35)
               (and
                (implies
                 ;; def=FStar.Seq.Permutation.fst(266,7-266,23); use=FStar.Seq.Permutation.fst(266,7-266,23)
                 (=
                  (Prims.op_Equality
                   Prims.int
                   (FStar.Seq.Base.length
                    uu___596
                    x_a918c65fa73c1607fca32132b5db6077_1
                    x_101891e2bd329c5eca37aef04521e577_4)
                   (BoxInt 0))
                  (BoxBool true))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(264,4-269,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 Prims.unit)
                    ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Permutation.fst(264,4-269,35)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Permutation.fst(264,4-269,35)
                     (ApplyTT @x3 @x4)))
                   :qid @query.12)))
                (implies
                 ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Permutation.fst(264,4-269,35)
                 (not
                  ;; def=FStar.Seq.Permutation.fst(266,7-266,23); use=FStar.Seq.Permutation.fst(266,7-266,23)
                  (=
                   (Prims.op_Equality
                    Prims.int
                    (FStar.Seq.Base.length
                     uu___596
                     x_a918c65fa73c1607fca32132b5db6077_1
                     x_101891e2bd329c5eca37aef04521e577_4)
                    (BoxInt 0))
                   (BoxBool true)))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(264,4-269,35)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.bool)
                     ;; def=FStar.Seq.Permutation.fst(266,7-269,35); use=FStar.Seq.Permutation.fst(266,7-269,35)
                     (=
                      (Prims.op_Equality
                       Prims.int
                       (FStar.Seq.Base.length
                        uu___596
                        x_a918c65fa73c1607fca32132b5db6077_1
                        x_101891e2bd329c5eca37aef04521e577_4)
                       (BoxInt 0))
                      @x4))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(264,4-269,35)
                    (and
                     ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(268,31-268,32)
                     (or
                      label_3
                      ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(268,31-268,32)
                      (not
                       (=
                        (FStar.Seq.Base.length
                         uu___596
                         x_a918c65fa73c1607fca32132b5db6077_1
                         x_101891e2bd329c5eca37aef04521e577_4)
                        (BoxInt 0))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(264,4-269,35)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType
                          @x5
                          (FStar.Seq.Base.seq uu___596 x_a918c65fa73c1607fca32132b5db6077_1))
                         ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Permutation.fst(264,4-269,35)
                         (= x_101891e2bd329c5eca37aef04521e577_4 @x5))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(264,4-269,35)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (Tm_refine_41ee16289fb0c6d8986ba2df6a8f077f uu___596))
                            ;; def=FStar.Seq.Permutation.fst(268,13-268,32); use=FStar.Seq.Permutation.fst(268,13-268,32)
                            (=
                             (FStar.Seq.Properties.un_snoc
                              uu___596
                              x_a918c65fa73c1607fca32132b5db6077_1
                              x_101891e2bd329c5eca37aef04521e577_4)
                             @x6))
                           ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(264,4-269,35)
                           (forall ((@x7 Term))
                            (! (implies
                              (HasType
                               @x7
                               (FStar.Seq.Base.seq uu___596 x_a918c65fa73c1607fca32132b5db6077_1))
                              ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(264,4-269,35)
                              (forall ((@x8 Term))
                               (! (implies
                                 (and
                                  (HasType @x8 x_a918c65fa73c1607fca32132b5db6077_1)
                                  ;; def=FStar.Seq.Permutation.fst(268,13-268,20); use=FStar.Seq.Permutation.fst(268,13-268,20)
                                  (=
                                   @x6
                                   (FStar.Pervasives.Native.Mktuple2
                                    uu___596
                                    uu___596
                                    (FStar.Seq.Base.seq
                                     uu___596
                                     x_a918c65fa73c1607fca32132b5db6077_1)
                                    x_a918c65fa73c1607fca32132b5db6077_1
                                    @x7
                                    @x8)))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(264,4-269,35)
                                 (and
                                  ;; def=FStar.Seq.Permutation.fst(264,4-269,35); use=FStar.Seq.Permutation.fst(269,31-269,35)
                                  (or
                                   label_4
                                   ;; def=FStar.Seq.Permutation.fst(264,4-269,35); use=FStar.Seq.Permutation.fst(269,31-269,35)
                                   (Valid
                                    ;; def=FStar.Seq.Permutation.fst(264,4-269,35); use=FStar.Seq.Permutation.fst(269,31-269,35)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     Prims.nat
                                     Prims.nat
                                     (FStar.Seq.Base.length
                                      uu___596
                                      x_a918c65fa73c1607fca32132b5db6077_1
                                      @x7)
                                     (FStar.Seq.Base.length
                                      uu___596
                                      x_a918c65fa73c1607fca32132b5db6077_1
                                      x_101891e2bd329c5eca37aef04521e577_4))))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(264,4-269,35)
                                  (forall ((@x9 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x9
                                       (FStar.Seq.Base.seq
                                        uu___596
                                        x_a918c65fa73c1607fca32132b5db6077_1))
                                      ;; def=FStar.Seq.Permutation.fsti(76,67-76,68); use=FStar.Seq.Permutation.fst(264,4-269,35)
                                      (= @x7 @x9))
                                     ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Permutation.fst(269,9-269,28)
                                     (and
                                      ;; def=FStar.Seq.Permutation.fsti(77,20-77,66); use=FStar.Seq.Permutation.fst(269,9-269,28)
                                      (or
                                       label_5
                                       ;; def=FStar.Seq.Permutation.fsti(77,20-77,66); use=FStar.Seq.Permutation.fst(269,9-269,28)
                                       (Valid
                                        ;; def=FStar.Seq.Permutation.fsti(77,20-77,66); use=FStar.Seq.Permutation.fst(269,9-269,28)
                                        (FStar.Seq.Base.equal
                                         uu___596
                                         x_a918c65fa73c1607fca32132b5db6077_1
                                         @x7
                                         (FStar.Seq.Base.create
                                          uu___596
                                          x_a918c65fa73c1607fca32132b5db6077_1
                                          (FStar.Seq.Base.length
                                           uu___596
                                           x_a918c65fa73c1607fca32132b5db6077_1
                                           @x7)
                                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit
                                           uu___596
                                           x_a918c65fa73c1607fca32132b5db6077_1
                                           x_36462a72b6a2c57fd3fe5d511f259deb_2
                                           x_d7f1956899e00f5aba0bb342e863a37e_3)))))
                                      ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(269,9-269,28)
                                      (forall ((@x10 Term))
                                       (! (implies
                                         (and
                                          (HasType @x10 Prims.unit)
                                          ;; def=FStar.Seq.Permutation.fsti(78,19-78,48); use=FStar.Seq.Permutation.fst(269,9-269,28)
                                          (Valid
                                           ;; def=FStar.Seq.Permutation.fsti(78,19-78,48); use=FStar.Seq.Permutation.fst(269,9-269,28)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                uu___596)
                                               x_a918c65fa73c1607fca32132b5db6077_1)
                                              x_36462a72b6a2c57fd3fe5d511f259deb_2)
                                             (FStar.Seq.Permutation.foldm_snoc
                                              uu___596
                                              x_a918c65fa73c1607fca32132b5db6077_1
                                              x_36462a72b6a2c57fd3fe5d511f259deb_2
                                              x_d7f1956899e00f5aba0bb342e863a37e_3
                                              @x7))
                                            (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit
                                             uu___596
                                             x_a918c65fa73c1607fca32132b5db6077_1
                                             x_36462a72b6a2c57fd3fe5d511f259deb_2
                                             x_d7f1956899e00f5aba0bb342e863a37e_3))))
                                         ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(269,9-269,28)
                                         (Valid
                                          ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(269,9-269,28)
                                          (ApplyTT @x3 @x10)))
                                        :qid @query.19))))
                                    :qid @query.18))))
                                :qid @query.17)))
                             :qid @query.16)))
                          :qid @query.15)))
                       :qid @query.14))))
                   :qid @query.13)))))
              :qid @query.10)))
           :qid @query.6)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Permutation.foldm_snoc_unit_seq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___63 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_f1f875d72c2d0f68b853c43988ed4968))
  :named @kick_partial_app_f1f875d72c2d0f68b853c43988ed4968))


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_1e2965ca0670538d3d65ed049b846cc1))
  :named @kick_partial_app_1e2965ca0670538d3d65ed049b846cc1))











; Encoding query formula : forall (a: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv a)
;   (m: FStar.Algebra.CommMonoid.Equiv.cm a eq)
;   (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         eq.eq (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.create 1 x)) x ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: a) (y: a). {:pattern m.mult x y} eq.eq (m.mult x y) (m.mult y x)) /\
;         (forall (x: a) (y: a) (z: a). {:pattern m.mult x (m.mult y z)}
;             eq.eq (m.mult x (m.mult y z)) (m.mult (m.mult x y) z)) /\
;         (forall (x: a). {:pattern m.mult x m.unit} eq.eq (m.mult x m.unit) x) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let foldm_snoc_singleton’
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
       (HasType @x0 (Tm_type uu___63))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___63 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___63 @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(274,4-274,22)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Seq.Permutation.fst(273,10-273,51); use=FStar.Seq.Permutation.fst(274,4-274,22)
              (or
               label_2
               ;; def=FStar.Seq.Permutation.fst(273,10-273,51); use=FStar.Seq.Permutation.fst(274,4-274,22)
               (Valid
                ;; def=FStar.Seq.Permutation.fst(273,10-273,51); use=FStar.Seq.Permutation.fst(274,4-274,22)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___63) @x0)
                   @x1)
                  (FStar.Seq.Permutation.foldm_snoc
                   uu___63
                   @x0
                   @x1
                   @x2
                   (FStar.Seq.Base.create uu___63 @x0 (BoxInt 1) @x3)))
                 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(274,4-274,22)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(274,4-274,22)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(274,4-274,22)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(274,4-274,22)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(274,4-274,22)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=FStar.Seq.Permutation.fst(246,10-246,78); use=FStar.Seq.Permutation.fst(274,4-274,20)
             (forall ((@x6 Term) (@x7 Term))
              (! (implies
                (and (HasType @x6 @x0) (HasType @x7 @x0))
                ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(274,4-274,20)
                (Valid
                 ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(274,4-274,20)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___63) @x0)
                    @x1)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___63)
                        @x0)
                       @x1)
                      @x2)
                     @x6)
                    @x7))
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___63)
                       @x0)
                      @x1)
                     @x2)
                    @x7)
                   @x6))))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___63)
                      @x0)
                     @x1)
                    @x2)
                   @x6)
                  @x7))
               :qid @query.4))
             ;; def=FStar.Seq.Permutation.fst(247,10-247,113); use=FStar.Seq.Permutation.fst(274,4-274,20)
             (forall ((@x6 Term) (@x7 Term) (@x8 Term))
              (! (implies
                (and (HasType @x6 @x0) (HasType @x7 @x0) (HasType @x8 @x0))
                ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(274,4-274,20)
                (Valid
                 ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(274,4-274,20)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___63) @x0)
                    @x1)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___63)
                        @x0)
                       @x1)
                      @x2)
                     @x6)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___63)
                         @x0)
                        @x1)
                       @x2)
                      @x7)
                     @x8)))
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___63)
                       @x0)
                      @x1)
                     @x2)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___63)
                         @x0)
                        @x1)
                       @x2)
                      @x6)
                     @x7))
                   @x8))))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___63)
                      @x0)
                     @x1)
                    @x2)
                   @x6)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___63)
                       @x0)
                      @x1)
                     @x2)
                    @x7)
                   @x8)))
               :qid @query.5))
             ;; def=FStar.Seq.Permutation.fst(248,10-248,75); use=FStar.Seq.Permutation.fst(274,4-274,20)
             (forall ((@x6 Term))
              (! (implies
                (HasType @x6 @x0)
                ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(274,4-274,20)
                (Valid
                 ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(274,4-274,20)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___63) @x0)
                    @x1)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___63)
                        @x0)
                       @x1)
                      @x2)
                     @x6)
                    (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit uu___63 @x0 @x1 @x2)))
                  @x6)))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___63)
                      @x0)
                     @x1)
                    @x2)
                   @x6)
                  (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit uu___63 @x0 @x1 @x2)))
               :qid @query.6)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(274,4-274,22)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(274,4-274,22)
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

; QUERY ID: (FStar.Seq.Permutation.foldm_snoc_singleton, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Calc.calc_pack (Universe Term Term Term Term) Term)
(declare-fun FStar.Preorder.relation (Universe Term) Term)
; Constructor
(declare-fun Prims.Cons (Universe Term Term Term) Term)
; Projector
(declare-fun Prims.Cons_@0 (Term) Universe)
; Projector
(declare-fun Prims.Cons_@a (Term) Term)
; Projector
(declare-fun Prims.Cons_@hd (Term) Term)
; Projector
(declare-fun Prims.Cons_@tl (Term) Term)
; Constructor
(declare-fun Prims.Nil (Universe Term) Term)
; Projector
(declare-fun Prims.Nil_@0 (Term) Universe)
; Projector
(declare-fun Prims.Nil_@a (Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
; Discriminator definition
(define-fun is-Prims.Cons ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 346)
  (=
   __@x0
   (Prims.Cons
    (Prims.Cons_@0 __@x0)
    (Prims.Cons_@a __@x0)
    (Prims.Cons_@hd __@x0)
    (Prims.Cons_@tl __@x0)))))
; Discriminator definition
(define-fun is-Prims.Nil ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 341) (= __@x0 (Prims.Nil (Prims.Nil_@0 __@x0) (Prims.Nil_@a __@x0)))))
; Assumption: Prims.list__uu___haseq
;;; Fact-ids: Name Prims.list__uu___haseq; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (Prims.list @u0 @x1)))
      :qid assumption_Prims.list__uu___haseq.1))
    :qid assumption_Prims.list__uu___haseq))
  :named assumption_Prims.list__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 346 (Term_constr_id (Prims.Cons @u0 @x1 @x2 @x3)))
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid constructor_distinct_Prims.Cons))
  :named constructor_distinct_Prims.Cons))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 341 (Term_constr_id (Prims.Nil @u0 @x1)))
    :pattern ((Prims.Nil @u0 @x1))
    :qid constructor_distinct_Prims.Nil))
  :named constructor_distinct_Prims.Nil))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 334 (Term_constr_id (Prims.list @u0 @x1)))
    :pattern ((Prims.list @u0 @x1))
    :qid constructor_distinct_Prims.list))
  :named constructor_distinct_Prims.list))
; data constructor typing elim
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x5)
      (HasTypeFuel @u0 @x4 (Prims.list @u1 @x5))))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5)))
    :qid data_elim_Prims.Cons))
  :named data_elim_Prims.Cons))
; data constructor typing elim
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Nil @u1 @x2) (Prims.list @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Nil @u1 @x2) (Prims.list @u1 @x3)))
    :qid data_elim_Prims.Nil))
  :named data_elim_Prims.Nil))
; data constructor typing intro
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Prims.list @u1 @x2)))
     (HasTypeFuel @u0 (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x2)))
    :qid data_typing_intro_Prims.Cons@tok))
  :named data_typing_intro_Prims.Cons@tok))
; data constructor typing intro
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel @u0 (Prims.Nil @u1 @x2) (Prims.list @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (Prims.Nil @u1 @x2) (Prims.list @u1 @x2)))
    :qid data_typing_intro_Prims.Nil@tok))
  :named data_typing_intro_Prims.Nil@tok))
; Equation for FStar.Preorder.relation
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.relation @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid equation_FStar.Preorder.relation))
  :named equation_FStar.Preorder.relation))
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
; inversion axiom
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (Prims.list @u2 @x3))
     (or
      (and (is-Prims.Nil @x1) (= @u2 (Prims.Nil_@0 @x1)) (= @x3 (Prims.Nil_@a @x1)))
      (and (is-Prims.Cons @x1) (= @u2 (Prims.Cons_@0 @x1)) (= @x3 (Prims.Cons_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (Prims.list @u2 @x3)))
    :qid fuel_guarded_inversion_Prims.list))
  :named fuel_guarded_inversion_Prims.list))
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
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (and
   ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (Prims.list@tok @u0)) :pattern ((Prims.list@tok @u0)) :qid kinding_Prims.list@tok))
   ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.list @u0 @x1) (Tm_type @u0)))
     :pattern ((Prims.list @u0 @x1))
     :qid kinding_Prims.list@tok.1)))
  :named kinding_Prims.list@tok))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@0 (Prims.Cons @u0 @x1 @x2 @x3)) @u0)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@0))
  :named projection_inverse_Prims.Cons_@0))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@a (Prims.Cons @u0 @x1 @x2 @x3)) @x1)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@a))
  :named projection_inverse_Prims.Cons_@a))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@hd (Prims.Cons @u0 @x1 @x2 @x3)) @x2)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@hd))
  :named projection_inverse_Prims.Cons_@hd))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@tl (Prims.Cons @u0 @x1 @x2 @x3)) @x3)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@tl))
  :named projection_inverse_Prims.Cons_@tl))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.Nil_@0 (Prims.Nil @u0 @x1)) @u0)
    :pattern ((Prims.Nil @u0 @x1))
    :qid projection_inverse_Prims.Nil_@0))
  :named projection_inverse_Prims.Nil_@0))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.Nil_@a (Prims.Nil @u0 @x1)) @x1)
    :pattern ((Prims.Nil @u0 @x1))
    :qid projection_inverse_Prims.Nil_@a))
  :named projection_inverse_Prims.Nil_@a))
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
; subterm ordering
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5))
     (and
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (Prims.Cons @u1 @x2 @x3 @x4)))
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x4 (Prims.Cons @u1 @x2 @x3 @x4)))))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5)))
    :qid subterm_ordering_Prims.Cons))
  :named subterm_ordering_Prims.Cons))
; name-token correspondence
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (Prims.list@tok @u0) @x1) (Prims.list @u0 @x1))
    :pattern ((ApplyTT (Prims.list@tok @u0) @x1))
    :pattern ((Prims.list @u0 @x1))
    :qid token_correspondence_Prims.list@tok))
  :named token_correspondence_Prims.list@tok))
; free var typing
;;; Fact-ids: Name FStar.Calc.calc_pack; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fsti(46,4-46,13); use=FStar.Calc.fsti(46,4-46,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.Calc.calc_pack @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Calc.calc_pack @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Calc.calc_pack))
  :named typing_FStar.Calc.calc_pack))
; free var typing
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.relation @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid typing_FStar.Preorder.relation))
  :named typing_FStar.Preorder.relation))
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
; universe local constant
(declare-fun uu___1023 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_871cd2423b8babea88667cb6b4fa84d5))
  :named @kick_partial_app_871cd2423b8babea88667cb6b4fa84d5))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_7cf07ce10fb2582704a00f09583f64fb))
  :named @kick_partial_app_7cf07ce10fb2582704a00f09583f64fb))




(declare-fun Tm_abs_349183aba1dc5a874c515a03c69dbc89 (Term Universe Term) Term)
; typing_Tm_abs_349183aba1dc5a874c515a03c69dbc89
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(289,6-289,13); use=FStar.Seq.Permutation.fst(281,4-291,5)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x0 @u1 @x2)
     (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1))
    :pattern ((Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x0 @u1 @x2))
    :qid typing_Tm_abs_349183aba1dc5a874c515a03c69dbc89))
  :named typing_Tm_abs_349183aba1dc5a874c515a03c69dbc89))
; interpretation_Tm_abs_349183aba1dc5a874c515a03c69dbc89
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(289,6-289,13); use=FStar.Seq.Permutation.fst(281,4-291,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u3 @x4) @x0) @x1)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u3) @x2) @x4)
       @x0)
      @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_349183aba1dc5a874c515a03c69dbc89))
  :named interpretation_Tm_abs_349183aba1dc5a874c515a03c69dbc89))










; _: unit   -> squash (calc_pack [             (fun x15 y16 -> eq.eq x15 y16 <: prop);             (fun x13 y14 -> eq.eq x13 y14 <: prop);             fun x11 y12 -> eq.eq x11 y12 <: prop           ]           (m.mult x (m.mult y z))           (m.mult y (m.mult x z)))
(declare-fun Tm_arrow_a2325f52764d93eecea40b922594825b (Universe Term Term Term Term Term Term) Term)
; kinding_Tm_arrow_a2325f52764d93eecea40b922594825b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Seq.Permutation.fst(281,4-291,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_arrow_a2325f52764d93eecea40b922594825b @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_arrow_a2325f52764d93eecea40b922594825b @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid kinding_Tm_arrow_a2325f52764d93eecea40b922594825b))
  :named kinding_Tm_arrow_a2325f52764d93eecea40b922594825b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Seq.Permutation.fst(281,4-291,5)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a2325f52764d93eecea40b922594825b @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_a2325f52764d93eecea40b922594825b @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid FStar.Seq.Permutation_pre_typing_Tm_arrow_a2325f52764d93eecea40b922594825b))
  :named FStar.Seq.Permutation_pre_typing_Tm_arrow_a2325f52764d93eecea40b922594825b))
; interpretation_Tm_arrow_a2325f52764d93eecea40b922594825b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Seq.Permutation.fst(281,4-291,5)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a2325f52764d93eecea40b922594825b @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Seq.Permutation.fst(281,4-291,5)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 Prims.unit)
         (HasType
          (ApplyTT @x0 @x8)
          (Prims.squash
           (FStar.Calc.calc_pack
            @u1
            @x2
            (Prims.Cons
             @u1
             (FStar.Preorder.relation @u1 @x2)
             (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
             (Prims.Cons
              @u1
              (FStar.Preorder.relation @u1 @x2)
              (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
              (Prims.Cons
               @u1
               (FStar.Preorder.relation @u1 @x2)
               (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
               (Prims.Nil @u1 (FStar.Preorder.relation @u1 @x2)))))
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1) @x2)
                @x3)
               @x4)
              @x5)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1) @x2)
                 @x3)
                @x4)
               @x6)
              @x7))
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1) @x2)
                @x3)
               @x4)
              @x6)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1) @x2)
                 @x3)
                @x4)
               @x5)
              @x7))))))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_a2325f52764d93eecea40b922594825b.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_a2325f52764d93eecea40b922594825b @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_a2325f52764d93eecea40b922594825b))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_a2325f52764d93eecea40b922594825b))






































; Encoding query formula : forall (a: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv a)
;   (m: FStar.Algebra.CommMonoid.Equiv.cm a eq)
;   (x: a)
;   (y: a)
;   (z: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         eq.eq (m.mult x (m.mult y z)) (m.mult y (m.mult x z)) ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: a). {:pattern eq.eq x x} eq.eq x x) /\
;         (forall (x: a) (y: a). {:pattern eq.eq x y} eq.eq x y ==> eq.eq y x) /\
;         (forall (x: a) (y: a) (z: a). {:pattern eq.eq x y; eq.eq y z}
;             eq.eq x y /\ eq.eq y z ==> eq.eq x z) ==>
;         (forall (pure_result: Prims.unit).
;             (forall (x: a) (y: a). {:pattern m.mult x y} eq.eq (m.mult x y) (m.mult y x)) /\
;             (forall (x: a) (y: a) (z: a). {:pattern m.mult x (m.mult y z)}
;                 eq.eq (m.mult x (m.mult y z)) (m.mult (m.mult x y) z)) /\
;             (forall (x: a). {:pattern m.mult x m.unit} eq.eq (m.mult x m.unit) x) ==>
;             (forall (_: Prims.unit).
;                 (* - Could not prove post-condition *)
;                 forall (_: Prims.unit).
;                   (* - Could not prove post-condition *)
;                   eq.eq y y /\ eq.eq (m.mult z x) (m.mult x z)) /\
;             (forall (any_result:
;                 (_: Prims.unit
;                     -> Prims.squash (FStar.Calc.calc_pack [
;                               (fun x15 y16 -> eq.eq x15 y16 <: Prims.prop);
;                               (fun x13 y14 -> eq.eq x13 y14 <: Prims.prop);
;                               fun x11 y12 -> eq.eq x11 y12 <: Prims.prop
;                             ]
;                             (m.mult x (m.mult y z))
;                             (m.mult y (m.mult x z))))).
;                 FStar.Range.labeled FStar.Calc.fsti(80,37-80,50)
;                   "Could not prove that this calc-chain is compatible"
;                   (forall (x: a) (y: a).
;                       (exists (w: a).
;                           (exists (w: a). (exists (w: a). x == w /\ eq.eq w w) /\ eq.eq w w) /\
;                           eq.eq w y) ==>
;                       eq.eq x y) /\
;                 (forall (pure_result: Prims.unit).
;                     eq.eq (m.mult x (m.mult y z)) (m.mult y (m.mult x z)) ==> p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let x_yz_to_y_xz’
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
       (HasType @x0 (Tm_type uu___1023))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___1023 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___1023 @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(281,4-291,5)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.Seq.Permutation.fst(278,10-280,39); use=FStar.Seq.Permutation.fst(281,4-291,5)
              (or
               label_2
               ;; def=FStar.Seq.Permutation.fst(278,10-280,39); use=FStar.Seq.Permutation.fst(281,4-291,5)
               (Valid
                ;; def=FStar.Seq.Permutation.fst(278,10-280,39); use=FStar.Seq.Permutation.fst(281,4-291,5)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023) @x0)
                   @x1)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                       @x0)
                      @x1)
                     @x2)
                    @x3)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                        @x0)
                       @x1)
                      @x2)
                     @x4)
                    @x5)))
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                      @x0)
                     @x1)
                    @x2)
                   @x4)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                       @x0)
                      @x1)
                     @x2)
                    @x3)
                   @x5))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(281,4-291,5)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(281,4-291,5)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(281,4-291,5)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(281,4-291,5)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(281,7-281,19)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 Prims.unit)
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,10-30,57); use=FStar.Seq.Permutation.fst(281,7-281,19)
             (forall ((@x8 Term))
              (! (implies
                (HasType @x8 @x0)
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,45-30,56); use=FStar.Seq.Permutation.fst(281,7-281,19)
                (Valid
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,45-30,56); use=FStar.Seq.Permutation.fst(281,7-281,19)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023) @x0)
                    @x1)
                   @x8)
                  @x8)))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023) @x0)
                    @x1)
                   @x8)
                  @x8))
               :qid @query.4))
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,10-31,75); use=FStar.Seq.Permutation.fst(281,7-281,19)
             (forall ((@x8 Term) (@x9 Term))
              (! (implies
                (and
                 (HasType @x8 @x0)
                 (HasType @x9 @x0)
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,47-31,58); use=FStar.Seq.Permutation.fst(281,7-281,19)
                 (Valid
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,47-31,58); use=FStar.Seq.Permutation.fst(281,7-281,19)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023)
                      @x0)
                     @x1)
                    @x8)
                   @x9)))
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,63-31,74); use=FStar.Seq.Permutation.fst(281,7-281,19)
                (Valid
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,63-31,74); use=FStar.Seq.Permutation.fst(281,7-281,19)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023) @x0)
                    @x1)
                   @x9)
                  @x8)))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023) @x0)
                    @x1)
                   @x8)
                  @x9))
               :qid @query.5))
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,10-32,101); use=FStar.Seq.Permutation.fst(281,7-281,19)
             (forall ((@x8 Term) (@x9 Term) (@x10 Term))
              (! (implies
                (and
                 (HasType @x8 @x0)
                 (HasType @x9 @x0)
                 (HasType @x10 @x0)
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,57-32,68); use=FStar.Seq.Permutation.fst(281,7-281,19)
                 (Valid
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,57-32,68); use=FStar.Seq.Permutation.fst(281,7-281,19)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023)
                      @x0)
                     @x1)
                    @x8)
                   @x9))
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,72-32,83); use=FStar.Seq.Permutation.fst(281,7-281,19)
                 (Valid
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,72-32,83); use=FStar.Seq.Permutation.fst(281,7-281,19)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023)
                      @x0)
                     @x1)
                    @x9)
                   @x10)))
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,89-32,100); use=FStar.Seq.Permutation.fst(281,7-281,19)
                (Valid
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,89-32,100); use=FStar.Seq.Permutation.fst(281,7-281,19)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023) @x0)
                    @x1)
                   @x8)
                  @x10)))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023) @x0)
                    @x1)
                   @x8)
                  @x9)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023) @x0)
                    @x1)
                   @x9)
                  @x10))
               :qid @query.6)))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(282,4-282,20)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 Prims.unit)
                ;; def=FStar.Seq.Permutation.fst(246,10-246,78); use=FStar.Seq.Permutation.fst(282,4-282,20)
                (forall ((@x9 Term) (@x10 Term))
                 (! (implies
                   (and (HasType @x9 @x0) (HasType @x10 @x0))
                   ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(282,4-282,20)
                   (Valid
                    ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(282,4-282,20)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023)
                        @x0)
                       @x1)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                           @x0)
                          @x1)
                         @x2)
                        @x9)
                       @x10))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                          @x0)
                         @x1)
                        @x2)
                       @x10)
                      @x9))))
                  :pattern
                   ((ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                         @x0)
                        @x1)
                       @x2)
                      @x9)
                     @x10))
                  :qid @query.8))
                ;; def=FStar.Seq.Permutation.fst(247,10-247,113); use=FStar.Seq.Permutation.fst(282,4-282,20)
                (forall ((@x9 Term) (@x10 Term) (@x11 Term))
                 (! (implies
                   (and (HasType @x9 @x0) (HasType @x10 @x0) (HasType @x11 @x0))
                   ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(282,4-282,20)
                   (Valid
                    ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(282,4-282,20)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023)
                        @x0)
                       @x1)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                           @x0)
                          @x1)
                         @x2)
                        @x9)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                            @x0)
                           @x1)
                          @x2)
                         @x10)
                        @x11)))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                          @x0)
                         @x1)
                        @x2)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                            @x0)
                           @x1)
                          @x2)
                         @x9)
                        @x10))
                      @x11))))
                  :pattern
                   ((ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                         @x0)
                        @x1)
                       @x2)
                      @x9)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                          @x0)
                         @x1)
                        @x2)
                       @x10)
                      @x11)))
                  :qid @query.9))
                ;; def=FStar.Seq.Permutation.fst(248,10-248,75); use=FStar.Seq.Permutation.fst(282,4-282,20)
                (forall ((@x9 Term))
                 (! (implies
                   (HasType @x9 @x0)
                   ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(282,4-282,20)
                   (Valid
                    ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(282,4-282,20)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023)
                        @x0)
                       @x1)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                           @x0)
                          @x1)
                         @x2)
                        @x9)
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit uu___1023 @x0 @x1 @x2)))
                     @x9)))
                  :pattern
                   ((ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                         @x0)
                        @x1)
                       @x2)
                      @x9)
                     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit uu___1023 @x0 @x1 @x2)))
                  :qid @query.10)))
               ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(281,4-291,5)
               (and
                ;; def=FStar.Seq.Permutation.fst(281,4-291,5); use=FStar.Seq.Permutation.fst(281,4-291,5)
                (forall ((@x9 Term))
                 (! (implies
                   (HasType @x9 Prims.unit)
                   ;; def=FStar.Seq.Permutation.fst(283,4-291,5); use=FStar.Seq.Permutation.fst(283,4-291,5)
                   (forall ((@x10 Term))
                    (! (implies
                      (HasType @x10 Prims.unit)
                      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,60-57,96); use=FStar.Seq.Permutation.fst(289,18-289,28)
                      (and
                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(289,18-289,28)
                       (or
                        label_3
                        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(289,18-289,28)
                        (Valid
                         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(289,18-289,28)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023)
                             @x0)
                            @x1)
                           @x4)
                          @x4)))
                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(289,18-289,28)
                       (or
                        label_4
                        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(289,18-289,28)
                        (Valid
                         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(289,18-289,28)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023)
                             @x0)
                            @x1)
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                                @x0)
                               @x1)
                              @x2)
                             @x5)
                            @x3))
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                               @x0)
                              @x1)
                             @x2)
                            @x3)
                           @x5))))))
                     :qid @query.12)))
                  :qid @query.11))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(281,4-291,5)
                (forall ((@x9 Term))
                 (! (implies
                   (HasType
                    @x9
                    (Tm_arrow_a2325f52764d93eecea40b922594825b uu___1023 @x0 @x1 @x2 @x3 @x4 @x5))
                   ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Permutation.fst(281,4-291,5)
                   (and
                    ;; def=FStar.Calc.fsti(43,4-43,55); use=FStar.Calc.fsti(43,4-43,55)
                    (forall ((@x10 Term) (@x11 Term))
                     (! (implies
                       (and
                        (HasType @x10 @x0)
                        (HasType @x11 @x0)
                        ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                        (exists ((@x12 Term))
                         (! (and
                           (HasType @x12 @x0)
                           ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                           (exists ((@x13 Term))
                            (! (and
                              (HasType @x13 @x0)
                              ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                              (exists ((@x14 Term))
                               (! (and
                                 (HasType @x14 @x0)
                                 ;; def=FStar.Calc.fsti(36,12-36,18); use=FStar.Calc.fsti(36,12-36,18)
                                 (= @x10 @x14)
                                 ;; def=FStar.Seq.Permutation.fst(285,6-285,13); use=FStar.Seq.Permutation.fst(281,4-291,5)
                                 (Valid
                                  ;; def=FStar.Seq.Permutation.fst(285,6-285,13); use=FStar.Seq.Permutation.fst(281,4-291,5)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                       uu___1023)
                                      @x0)
                                     @x1)
                                    @x14)
                                   @x13)))
                                :qid @query.17))
                              ;; def=FStar.Seq.Permutation.fst(287,6-287,13); use=FStar.Seq.Permutation.fst(281,4-291,5)
                              (Valid
                               ;; def=FStar.Seq.Permutation.fst(287,6-287,13); use=FStar.Seq.Permutation.fst(281,4-291,5)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                    uu___1023)
                                   @x0)
                                  @x1)
                                 @x13)
                                @x12)))
                             :qid @query.16))
                           ;; def=FStar.Seq.Permutation.fst(289,6-289,13); use=FStar.Seq.Permutation.fst(281,4-291,5)
                           (Valid
                            ;; def=FStar.Seq.Permutation.fst(289,6-289,13); use=FStar.Seq.Permutation.fst(281,4-291,5)
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023)
                                @x0)
                               @x1)
                              @x12)
                             @x11)))
                          :qid @query.15)))
                       ;; def=FStar.Seq.Permutation.fst(283,9-283,16); use=FStar.Seq.Permutation.fst(281,4-291,5)
                       (or
                        label_5
                        ;; def=FStar.Seq.Permutation.fst(283,9-283,16); use=FStar.Seq.Permutation.fst(281,4-291,5)
                        (Valid
                         ;; def=FStar.Seq.Permutation.fst(283,9-283,16); use=FStar.Seq.Permutation.fst(281,4-291,5)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023)
                             @x0)
                            @x1)
                           @x10)
                          @x11))))
                      :qid @query.14))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(281,4-291,5)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType @x10 Prims.unit)
                        ;; def=FStar.Seq.Permutation.fst(283,9-283,16); use=FStar.Seq.Permutation.fst(281,4-291,5)
                        (Valid
                         ;; def=FStar.Seq.Permutation.fst(283,9-283,16); use=FStar.Seq.Permutation.fst(281,4-291,5)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1023)
                             @x0)
                            @x1)
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                                @x0)
                               @x1)
                              @x2)
                             @x3)
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                  uu___1023)
                                 @x0)
                                @x1)
                               @x2)
                              @x4)
                             @x5)))
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                               @x0)
                              @x1)
                             @x2)
                            @x4)
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1023)
                                @x0)
                               @x1)
                              @x2)
                             @x3)
                            @x5)))))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(281,4-291,5)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(281,4-291,5)
                        (ApplyTT @x6 @x10)))
                      :qid @query.18))))
                  :qid @query.13))))
              :qid @query.7)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Permutation.x_yz_to_y_xz, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___171 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(294,4-294,80); use=FStar.Seq.Permutation.fst(295,4-296,57)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))

(declare-fun Tm_refine_bc897e22daced5d2769b187e89316b2d (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(295,4-296,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_bc897e22daced5d2769b187e89316b2d @u0 @x1 @x2 @x3)
     (Tm_type (U_max @u0 @u0)))
    :pattern
     ((HasType
       (Tm_refine_bc897e22daced5d2769b187e89316b2d @u0 @x1 @x2 @x3)
       (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_bc897e22daced5d2769b187e89316b2d))
  :named refinement_kinding_Tm_refine_bc897e22daced5d2769b187e89316b2d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(295,4-296,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bc897e22daced5d2769b187e89316b2d @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u2 (FStar.Seq.Base.seq @u2 @x3) @x3))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Permutation.fst(295,4-296,57)
      (=
       (FStar.Seq.Base.append @u2 @x3 @x4 @x5)
       (FStar.Seq.Properties.snoc
        @u2
        @x3
        (FStar.Pervasives.Native.fst @u2 @u2 (FStar.Seq.Base.seq @u2 @x3) @x3 @x1)
        (FStar.Pervasives.Native.snd @u2 @u2 (FStar.Seq.Base.seq @u2 @x3) @x3 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bc897e22daced5d2769b187e89316b2d @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_bc897e22daced5d2769b187e89316b2d))
  :named refinement_interpretation_Tm_refine_bc897e22daced5d2769b187e89316b2d))
; haseq for Tm_refine_bc897e22daced5d2769b187e89316b2d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(295,4-296,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u0) (Tm_refine_bc897e22daced5d2769b187e89316b2d @u0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2 @u0 @u0 (FStar.Seq.Base.seq @u0 @x1) @x1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u0) (Tm_refine_bc897e22daced5d2769b187e89316b2d @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_bc897e22daced5d2769b187e89316b2d))
  :named haseqTm_refine_bc897e22daced5d2769b187e89316b2d))

; Encoding query formula : forall (a: Type)
;   (s1: FStar.Seq.Base.seq a)
;   (s2: FStar.Seq.Base.seq a {FStar.Seq.Base.length s2 <> 0}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       FStar.Seq.Base.length (FStar.Seq.Base.append s1 s2) <> 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc (FStar.Seq.Base.append s1 s2)) ==
;           FStar.Seq.Base.append s1 (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc s2)) ==>
;           p pure_result) ==>
;       FStar.Seq.Base.length (FStar.Seq.Base.append s1 s2) <> 0 /\
;       (forall (return_val: s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s <> 0}).
;           return_val == FStar.Seq.Base.append s1 s2 ==>
;           (forall (any_result:
;               r:
;               (FStar.Seq.Base.seq a & a)
;                 { FStar.Seq.Base.append s1 s2 ==
;                   FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                     (FStar.Pervasives.Native.snd r) }).
;               FStar.Seq.Properties.un_snoc (FStar.Seq.Base.append s1 s2) == any_result ==>
;               (forall (return_val:
;                   r:
;                   (FStar.Seq.Base.seq a & a)
;                     { FStar.Seq.Base.append s1 s2 ==
;                       FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                         (FStar.Pervasives.Native.snd r) }).
;                   return_val == FStar.Seq.Properties.un_snoc (FStar.Seq.Base.append s1 s2) ==>
;                   FStar.Seq.Properties.un_snoc (FStar.Seq.Base.append s1 s2) == return_val ==>
;                   (forall (any_result: FStar.Seq.Base.seq a).
;                       FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc (FStar.Seq.Base.append
;                                 s1
;                                 s2)) ==
;                       any_result ==>
;                       (forall (any_result: Prims.prop).
;                           FStar.Seq.Base.equal (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc
;                                     (FStar.Seq.Base.append s1 s2)))
;                             (FStar.Seq.Base.append s1
;                                 (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc s2))) ==
;                           any_result ==>
;                           FStar.Seq.Base.equal (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc
;                                     (FStar.Seq.Base.append s1 s2)))
;                             (FStar.Seq.Base.append s1
;                                 (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc s2))) /\
;                           (forall (pure_result: Prims.unit).
;                               FStar.Seq.Base.equal (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc
;                                         (FStar.Seq.Base.append s1 s2)))
;                                 (FStar.Seq.Base.append s1
;                                     (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc s2))) ==>
;                               p pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_un_snoc_append’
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
       (HasType @x0 (Tm_type uu___171))
       (HasType @x1 (FStar.Seq.Base.seq uu___171 @x0))
       (HasType @x2 (Tm_refine_5d9696350a157477e21b91be2606dfff uu___171 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Seq.Permutation.fst(295,4-296,57); use=FStar.Seq.Permutation.fst(295,4-296,57)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(294,28-294,42)
          (or
           label_1
           ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(295,4-296,57)
           (not
            (=
             (FStar.Seq.Base.length uu___171 @x0 (FStar.Seq.Base.append uu___171 @x0 @x1 @x2))
             (BoxInt 0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(295,4-296,57)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_2 (HasType @x4 Prims.unit))
               ;; def=FStar.Seq.Permutation.fst(294,10-294,80); use=FStar.Seq.Permutation.fst(295,4-296,57)
               (or
                label_3
                ;; def=FStar.Seq.Permutation.fst(294,10-294,80); use=FStar.Seq.Permutation.fst(295,4-296,57)
                (=
                 (FStar.Pervasives.Native.fst
                  uu___171
                  uu___171
                  (FStar.Seq.Base.seq uu___171 @x0)
                  @x0
                  (FStar.Seq.Properties.un_snoc
                   uu___171
                   @x0
                   (FStar.Seq.Base.append uu___171 @x0 @x1 @x2)))
                 (FStar.Seq.Base.append
                  uu___171
                  @x0
                  @x1
                  (FStar.Pervasives.Native.fst
                   uu___171
                   uu___171
                   (FStar.Seq.Base.seq uu___171 @x0)
                   @x0
                   (FStar.Seq.Properties.un_snoc uu___171 @x0 @x2))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(295,4-296,57)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(295,4-296,57)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(295,4-296,57)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(295,4-296,57)
                (ApplyTT @x3 @x4)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(295,4-296,57)
          (and
           ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(295,40-295,54)
           (or
            label_4
            ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(295,40-295,54)
            (not
             (=
              (FStar.Seq.Base.length uu___171 @x0 (FStar.Seq.Base.append uu___171 @x0 @x1 @x2))
              (BoxInt 0))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(295,4-296,57)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_refine_5d9696350a157477e21b91be2606dfff uu___171 @x0))
               ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(295,4-296,57)
               (= @x4 (FStar.Seq.Base.append uu___171 @x0 @x1 @x2)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(295,4-296,57)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (Tm_refine_bc897e22daced5d2769b187e89316b2d uu___171 @x0 @x1 @x2))
                  ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(295,27-295,55)
                  (=
                   (FStar.Seq.Properties.un_snoc
                    uu___171
                    @x0
                    (FStar.Seq.Base.append uu___171 @x0 @x1 @x2))
                   @x5))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(295,4-296,57)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (Tm_refine_bc897e22daced5d2769b187e89316b2d uu___171 @x0 @x1 @x2))
                     ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(295,4-296,57)
                     (=
                      @x6
                      (FStar.Seq.Properties.un_snoc
                       uu___171
                       @x0
                       (FStar.Seq.Base.append uu___171 @x0 @x1 @x2)))
                     ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.Seq.Permutation.fst(295,4-296,57)
                     (=
                      (FStar.Seq.Properties.un_snoc
                       uu___171
                       @x0
                       (FStar.Seq.Base.append uu___171 @x0 @x1 @x2))
                      @x6))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(295,4-296,57)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 (FStar.Seq.Base.seq uu___171 @x0))
                        ;; def=FStar.Seq.Base.fsti(166,21-166,23); use=FStar.Seq.Permutation.fst(295,4-296,57)
                        (=
                         (FStar.Pervasives.Native.fst
                          uu___171
                          uu___171
                          (FStar.Seq.Base.seq uu___171 @x0)
                          @x0
                          (FStar.Seq.Properties.un_snoc
                           uu___171
                           @x0
                           (FStar.Seq.Base.append uu___171 @x0 @x1 @x2)))
                         @x7))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(295,4-296,57)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 Prims.prop)
                           ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Permutation.fst(295,4-296,57)
                           (=
                            (FStar.Seq.Base.equal
                             uu___171
                             @x0
                             (FStar.Pervasives.Native.fst
                              uu___171
                              uu___171
                              (FStar.Seq.Base.seq uu___171 @x0)
                              @x0
                              (FStar.Seq.Properties.un_snoc
                               uu___171
                               @x0
                               (FStar.Seq.Base.append uu___171 @x0 @x1 @x2)))
                             (FStar.Seq.Base.append
                              uu___171
                              @x0
                              @x1
                              (FStar.Pervasives.Native.fst
                               uu___171
                               uu___171
                               (FStar.Seq.Base.seq uu___171 @x0)
                               @x0
                               (FStar.Seq.Properties.un_snoc uu___171 @x0 @x2))))
                            @x8))
                          ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Permutation.fst(295,4-295,10)
                          (and
                           ;; def=FStar.Seq.Permutation.fst(295,11-296,57); use=FStar.Seq.Permutation.fst(295,4-295,10)
                           (or
                            label_5
                            ;; def=FStar.Seq.Permutation.fst(295,11-296,57); use=FStar.Seq.Permutation.fst(295,4-295,10)
                            (Valid
                             ;; def=FStar.Seq.Permutation.fst(295,11-296,57); use=FStar.Seq.Permutation.fst(295,4-295,10)
                             (FStar.Seq.Base.equal
                              uu___171
                              @x0
                              (FStar.Pervasives.Native.fst
                               uu___171
                               uu___171
                               (FStar.Seq.Base.seq uu___171 @x0)
                               @x0
                               (FStar.Seq.Properties.un_snoc
                                uu___171
                                @x0
                                (FStar.Seq.Base.append uu___171 @x0 @x1 @x2)))
                              (FStar.Seq.Base.append
                               uu___171
                               @x0
                               @x1
                               (FStar.Pervasives.Native.fst
                                uu___171
                                uu___171
                                (FStar.Seq.Base.seq uu___171 @x0)
                                @x0
                                (FStar.Seq.Properties.un_snoc uu___171 @x0 @x2))))))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(295,4-295,10)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.unit)
                               ;; def=FStar.Seq.Permutation.fst(295,11-296,57); use=FStar.Seq.Permutation.fst(295,4-295,10)
                               (Valid
                                ;; def=FStar.Seq.Permutation.fst(295,11-296,57); use=FStar.Seq.Permutation.fst(295,4-295,10)
                                (FStar.Seq.Base.equal
                                 uu___171
                                 @x0
                                 (FStar.Pervasives.Native.fst
                                  uu___171
                                  uu___171
                                  (FStar.Seq.Base.seq uu___171 @x0)
                                  @x0
                                  (FStar.Seq.Properties.un_snoc
                                   uu___171
                                   @x0
                                   (FStar.Seq.Base.append uu___171 @x0 @x1 @x2)))
                                 (FStar.Seq.Base.append
                                  uu___171
                                  @x0
                                  @x1
                                  (FStar.Pervasives.Native.fst
                                   uu___171
                                   uu___171
                                   (FStar.Seq.Base.seq uu___171 @x0)
                                   @x0
                                   (FStar.Seq.Properties.un_snoc uu___171 @x0 @x2))))))
                              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(295,4-295,10)
                              (Valid
                               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(295,4-295,10)
                               (ApplyTT @x3 @x9)))
                             :qid @query.9))))
                         :qid @query.8)))
                      :qid @query.7)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Permutation.lemma_un_snoc_append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___1850 () Universe)
; a : Type (Type)
(declare-fun x_5bca4130c6edf04850a4f9c0885fe535_1 () Term)
; binder_x_5bca4130c6edf04850a4f9c0885fe535_1
;;; Fact-ids: 
(assert
 (! (HasType x_5bca4130c6edf04850a4f9c0885fe535_1 (Tm_type uu___1850))
  :named binder_x_5bca4130c6edf04850a4f9c0885fe535_1))
; eq : FStar.Algebra.CommMonoid.Equiv.equiv a (FStar.Algebra.CommMonoid.Equiv.equiv a)
(declare-fun x_d431fd1c972d1e107ea9d86dc99fa389_2 () Term)
; binder_x_d431fd1c972d1e107ea9d86dc99fa389_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_d431fd1c972d1e107ea9d86dc99fa389_2
   (FStar.Algebra.CommMonoid.Equiv.equiv uu___1850 x_5bca4130c6edf04850a4f9c0885fe535_1))
  :named binder_x_d431fd1c972d1e107ea9d86dc99fa389_2))
; m : FStar.Algebra.CommMonoid.Equiv.cm a eq (FStar.Algebra.CommMonoid.Equiv.cm a eq)
(declare-fun x_0d9ab9830835880191407bb5cc1b5eb2_3 () Term)
; binder_x_0d9ab9830835880191407bb5cc1b5eb2_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_0d9ab9830835880191407bb5cc1b5eb2_3
   (FStar.Algebra.CommMonoid.Equiv.cm
    uu___1850
    x_5bca4130c6edf04850a4f9c0885fe535_1
    x_d431fd1c972d1e107ea9d86dc99fa389_2))
  :named binder_x_0d9ab9830835880191407bb5cc1b5eb2_3))
; s1 : FStar.Seq.Base.seq a (FStar.Seq.Base.seq a)
(declare-fun x_3bcca05110ed65b11fd8f63d3f24ed27_4 () Term)
; binder_x_3bcca05110ed65b11fd8f63d3f24ed27_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_3bcca05110ed65b11fd8f63d3f24ed27_4
   (FStar.Seq.Base.seq uu___1850 x_5bca4130c6edf04850a4f9c0885fe535_1))
  :named binder_x_3bcca05110ed65b11fd8f63d3f24ed27_4))
; s2 : FStar.Seq.Base.seq a (FStar.Seq.Base.seq a)
(declare-fun x_3bcca05110ed65b11fd8f63d3f24ed27_5 () Term)
; binder_x_3bcca05110ed65b11fd8f63d3f24ed27_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_3bcca05110ed65b11fd8f63d3f24ed27_5
   (FStar.Seq.Base.seq uu___1850 x_5bca4130c6edf04850a4f9c0885fe535_1))
  :named binder_x_3bcca05110ed65b11fd8f63d3f24ed27_5))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Seq.Permutation.foldm_snoc_append (Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Seq.Permutation.foldm_snoc_append@tok (Universe) Term)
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
(declare-fun Tm_refine_fd991defdef199071b9302794e1e4d39 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(304,4-330,8)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_fd991defdef199071b9302794e1e4d39 @u0) (Tm_type (U_max @u0 @u0)))
    :pattern ((HasType (Tm_refine_fd991defdef199071b9302794e1e4d39 @u0) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_fd991defdef199071b9302794e1e4d39))
  :named refinement_kinding_Tm_refine_fd991defdef199071b9302794e1e4d39))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(304,4-330,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fd991defdef199071b9302794e1e4d39 @u2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        @u2
        @u2
        (FStar.Seq.Base.seq @u2 x_5bca4130c6edf04850a4f9c0885fe535_1)
        x_5bca4130c6edf04850a4f9c0885fe535_1))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Permutation.fst(304,4-330,8)
      (=
       x_3bcca05110ed65b11fd8f63d3f24ed27_5
       (FStar.Seq.Properties.snoc
        @u2
        x_5bca4130c6edf04850a4f9c0885fe535_1
        (FStar.Pervasives.Native.fst
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_5bca4130c6edf04850a4f9c0885fe535_1)
         x_5bca4130c6edf04850a4f9c0885fe535_1
         @x1)
        (FStar.Pervasives.Native.snd
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_5bca4130c6edf04850a4f9c0885fe535_1)
         x_5bca4130c6edf04850a4f9c0885fe535_1
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fd991defdef199071b9302794e1e4d39 @u2)))
    :qid refinement_interpretation_Tm_refine_fd991defdef199071b9302794e1e4d39))
  :named refinement_interpretation_Tm_refine_fd991defdef199071b9302794e1e4d39))
; haseq for Tm_refine_fd991defdef199071b9302794e1e4d39
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(304,4-330,8)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_fd991defdef199071b9302794e1e4d39 @u0)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2
        @u0
        @u0
        (FStar.Seq.Base.seq @u0 x_5bca4130c6edf04850a4f9c0885fe535_1)
        x_5bca4130c6edf04850a4f9c0885fe535_1))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_fd991defdef199071b9302794e1e4d39 @u0))))
    :qid haseqTm_refine_fd991defdef199071b9302794e1e4d39))
  :named haseqTm_refine_fd991defdef199071b9302794e1e4d39))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_3ac7ddc84de3a196a33b76d3de63f6ac))
  :named @kick_partial_app_3ac7ddc84de3a196a33b76d3de63f6ac))

; x14: a -> y15: a -> prop
(declare-fun Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29 (Universe) Term)
; kinding_Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(299,27-299,28); use=FStar.Seq.Permutation.fst(299,27-330,7)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29))
  :named kinding_Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(299,27-299,28); use=FStar.Seq.Permutation.fst(299,27-330,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29 @u2)))
    :qid FStar.Seq.Permutation_pre_typing_Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29))
  :named FStar.Seq.Permutation_pre_typing_Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29))
; interpretation_Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(299,27-299,28); use=FStar.Seq.Permutation.fst(299,27-330,7)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29 @u1))
     (and
      ;; def=FStar.Seq.Permutation.fst(299,27-299,28); use=FStar.Seq.Permutation.fst(299,27-330,7)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_5bca4130c6edf04850a4f9c0885fe535_1)
          (HasType @x3 x_5bca4130c6edf04850a4f9c0885fe535_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29.1))
      (IsTotFun @x0)
      ;; def=FStar.Seq.Permutation.fst(299,27-299,28); use=FStar.Seq.Permutation.fst(299,27-330,7)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_5bca4130c6edf04850a4f9c0885fe535_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29 @u1)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29))
(declare-fun Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 (Universe) Term)
; typing_Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(313,8-313,15); use=FStar.Seq.Permutation.fst(310,6-330,7)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u0)
     (Tm_arrow_c9bd8264c9e88603422e0b9a67e84b29 @u0))
    :pattern ((Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u0))
    :qid typing_Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0))
  :named typing_Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0))
; interpretation_Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(313,8-313,15); use=FStar.Seq.Permutation.fst(310,6-330,7)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u2) @x0) @x1)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2)
         x_5bca4130c6edf04850a4f9c0885fe535_1)
        x_d431fd1c972d1e107ea9d86dc99fa389_2)
       @x0)
      @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u2) @x0) @x1))
    :qid interpretation_Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0))
  :named interpretation_Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0))
; _: unit   -> squash (calc_pack [fun x14 y15 -> eq.eq x14 y15 <: prop]           (foldm_snoc m (append s1 s2))           (foldm_snoc m (snoc (append s1 b) b)))
(declare-fun Tm_arrow_262f1b52bc66202407e0fa532eca60c1 (Universe Term Term) Term)
; kinding_Tm_arrow_262f1b52bc66202407e0fa532eca60c1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(310,6-330,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_262f1b52bc66202407e0fa532eca60c1 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_262f1b52bc66202407e0fa532eca60c1 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_262f1b52bc66202407e0fa532eca60c1))
  :named kinding_Tm_arrow_262f1b52bc66202407e0fa532eca60c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(310,6-330,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_262f1b52bc66202407e0fa532eca60c1 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_262f1b52bc66202407e0fa532eca60c1 @u2 @x3 @x4)))
    :qid FStar.Seq.Permutation_pre_typing_Tm_arrow_262f1b52bc66202407e0fa532eca60c1))
  :named FStar.Seq.Permutation_pre_typing_Tm_arrow_262f1b52bc66202407e0fa532eca60c1))
; interpretation_Tm_arrow_262f1b52bc66202407e0fa532eca60c1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(310,6-330,7)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_262f1b52bc66202407e0fa532eca60c1 @u1 @x2 @x3))
     (and
      ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(310,6-330,7)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType
          (ApplyTT @x0 @x4)
          (Prims.squash
           (FStar.Calc.calc_pack
            @u1
            x_5bca4130c6edf04850a4f9c0885fe535_1
            (Prims.Cons
             @u1
             (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)
             (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u1)
             (Prims.Nil @u1 (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)))
            (FStar.Seq.Permutation.foldm_snoc
             @u1
             x_5bca4130c6edf04850a4f9c0885fe535_1
             x_d431fd1c972d1e107ea9d86dc99fa389_2
             x_0d9ab9830835880191407bb5cc1b5eb2_3
             (FStar.Seq.Base.append
              @u1
              x_5bca4130c6edf04850a4f9c0885fe535_1
              x_3bcca05110ed65b11fd8f63d3f24ed27_4
              x_3bcca05110ed65b11fd8f63d3f24ed27_5))
            (FStar.Seq.Permutation.foldm_snoc
             @u1
             x_5bca4130c6edf04850a4f9c0885fe535_1
             x_d431fd1c972d1e107ea9d86dc99fa389_2
             x_0d9ab9830835880191407bb5cc1b5eb2_3
             (FStar.Seq.Properties.snoc
              @u1
              x_5bca4130c6edf04850a4f9c0885fe535_1
              (FStar.Seq.Base.append
               @u1
               x_5bca4130c6edf04850a4f9c0885fe535_1
               x_3bcca05110ed65b11fd8f63d3f24ed27_4
               @x2)
              @x3))))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_262f1b52bc66202407e0fa532eca60c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_262f1b52bc66202407e0fa532eca60c1 @u1 @x2 @x3)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_262f1b52bc66202407e0fa532eca60c1))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_262f1b52bc66202407e0fa532eca60c1))
(declare-fun Tm_refine_a7049906f7c1df021c0b5906f702b01a (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Permutation.fst(318,38-318,45)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_a7049906f7c1df021c0b5906f702b01a @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a7049906f7c1df021c0b5906f702b01a @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a7049906f7c1df021c0b5906f702b01a))
  :named refinement_kinding_Tm_refine_a7049906f7c1df021c0b5906f702b01a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Permutation.fst(318,38-318,45)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a7049906f7c1df021c0b5906f702b01a @u2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 x_5bca4130c6edf04850a4f9c0885fe535_1))
      ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(318,38-318,45)
      (not (= (FStar.Seq.Base.length @u2 x_5bca4130c6edf04850a4f9c0885fe535_1 @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a7049906f7c1df021c0b5906f702b01a @u2)))
    :qid refinement_interpretation_Tm_refine_a7049906f7c1df021c0b5906f702b01a))
  :named refinement_interpretation_Tm_refine_a7049906f7c1df021c0b5906f702b01a))
; haseq for Tm_refine_a7049906f7c1df021c0b5906f702b01a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Permutation.fst(318,38-318,45)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a7049906f7c1df021c0b5906f702b01a @u0)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 x_5bca4130c6edf04850a4f9c0885fe535_1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_a7049906f7c1df021c0b5906f702b01a @u0))))
    :qid haseqTm_refine_a7049906f7c1df021c0b5906f702b01a))
  :named haseqTm_refine_a7049906f7c1df021c0b5906f702b01a))
(declare-fun Tm_refine_dc4be41adf6d90b594e17d3585cf114b (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(317,10-318,79)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_dc4be41adf6d90b594e17d3585cf114b @u0) (Tm_type (U_max @u0 @u0)))
    :pattern ((HasType (Tm_refine_dc4be41adf6d90b594e17d3585cf114b @u0) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_dc4be41adf6d90b594e17d3585cf114b))
  :named refinement_kinding_Tm_refine_dc4be41adf6d90b594e17d3585cf114b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(317,10-318,79)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dc4be41adf6d90b594e17d3585cf114b @u2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        @u2
        @u2
        (FStar.Seq.Base.seq @u2 x_5bca4130c6edf04850a4f9c0885fe535_1)
        x_5bca4130c6edf04850a4f9c0885fe535_1))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Permutation.fst(317,10-318,79)
      (=
       (FStar.Seq.Base.append
        @u2
        x_5bca4130c6edf04850a4f9c0885fe535_1
        x_3bcca05110ed65b11fd8f63d3f24ed27_4
        x_3bcca05110ed65b11fd8f63d3f24ed27_5)
       (FStar.Seq.Properties.snoc
        @u2
        x_5bca4130c6edf04850a4f9c0885fe535_1
        (FStar.Pervasives.Native.fst
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_5bca4130c6edf04850a4f9c0885fe535_1)
         x_5bca4130c6edf04850a4f9c0885fe535_1
         @x1)
        (FStar.Pervasives.Native.snd
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_5bca4130c6edf04850a4f9c0885fe535_1)
         x_5bca4130c6edf04850a4f9c0885fe535_1
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dc4be41adf6d90b594e17d3585cf114b @u2)))
    :qid refinement_interpretation_Tm_refine_dc4be41adf6d90b594e17d3585cf114b))
  :named refinement_interpretation_Tm_refine_dc4be41adf6d90b594e17d3585cf114b))
; haseq for Tm_refine_dc4be41adf6d90b594e17d3585cf114b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(317,10-318,79)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_dc4be41adf6d90b594e17d3585cf114b @u0)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2
        @u0
        @u0
        (FStar.Seq.Base.seq @u0 x_5bca4130c6edf04850a4f9c0885fe535_1)
        x_5bca4130c6edf04850a4f9c0885fe535_1))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_dc4be41adf6d90b594e17d3585cf114b @u0))))
    :qid haseqTm_refine_dc4be41adf6d90b594e17d3585cf114b))
  :named haseqTm_refine_dc4be41adf6d90b594e17d3585cf114b))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_086f62f87ffe2165e4b0980ab090f7aa))
  :named @kick_partial_app_086f62f87ffe2165e4b0980ab090f7aa))








; _: unit   -> squash (calc_pack [             (fun x16 y17 -> eq.eq x16 y17 <: prop);             fun x14 y15 -> eq.eq x14 y15 <: prop           ]           (foldm_snoc m (append s1 s2))           (m.mult b (foldm_snoc m (append s1 b))))
(declare-fun Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0 (Universe Term Term) Term)
; kinding_Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(310,6-330,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0))
  :named kinding_Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(310,6-330,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0 @u2 @x3 @x4)))
    :qid FStar.Seq.Permutation_pre_typing_Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0))
  :named FStar.Seq.Permutation_pre_typing_Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0))
; interpretation_Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(310,6-330,7)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0 @u1 @x2 @x3))
     (and
      ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(310,6-330,7)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType
          (ApplyTT @x0 @x4)
          (Prims.squash
           (FStar.Calc.calc_pack
            @u1
            x_5bca4130c6edf04850a4f9c0885fe535_1
            (Prims.Cons
             @u1
             (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)
             (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u1)
             (Prims.Cons
              @u1
              (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)
              (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u1)
              (Prims.Nil @u1 (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1))))
            (FStar.Seq.Permutation.foldm_snoc
             @u1
             x_5bca4130c6edf04850a4f9c0885fe535_1
             x_d431fd1c972d1e107ea9d86dc99fa389_2
             x_0d9ab9830835880191407bb5cc1b5eb2_3
             (FStar.Seq.Base.append
              @u1
              x_5bca4130c6edf04850a4f9c0885fe535_1
              x_3bcca05110ed65b11fd8f63d3f24ed27_4
              x_3bcca05110ed65b11fd8f63d3f24ed27_5))
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1)
                 x_5bca4130c6edf04850a4f9c0885fe535_1)
                x_d431fd1c972d1e107ea9d86dc99fa389_2)
               x_0d9ab9830835880191407bb5cc1b5eb2_3)
              @x2)
             (FStar.Seq.Permutation.foldm_snoc
              @u1
              x_5bca4130c6edf04850a4f9c0885fe535_1
              x_d431fd1c972d1e107ea9d86dc99fa389_2
              x_0d9ab9830835880191407bb5cc1b5eb2_3
              (FStar.Seq.Base.append
               @u1
               x_5bca4130c6edf04850a4f9c0885fe535_1
               x_3bcca05110ed65b11fd8f63d3f24ed27_4
               @x3)))))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0 @u1 @x2 @x3)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0))



















; _: unit   -> squash (calc_pack [             (fun x20 y21 -> eq.eq x20 y21 <: prop);             (fun x18 y19 -> eq.eq x18 y19 <: prop);             (fun x16 y17 -> eq.eq x16 y17 <: prop);             fun x14 y15 -> eq.eq x14 y15 <: prop           ]           (foldm_snoc m (append s1 s2))           (m.mult (foldm_snoc m s1) (m.mult b (foldm_snoc m b))))
(declare-fun Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6 (Universe Term Term) Term)
; kinding_Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(310,6-330,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6))
  :named kinding_Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(310,6-330,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6 @u2 @x3 @x4)))
    :qid FStar.Seq.Permutation_pre_typing_Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6))
  :named FStar.Seq.Permutation_pre_typing_Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6))
; interpretation_Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(310,6-330,7)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6 @u1 @x2 @x3))
     (and
      ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(310,6-330,7)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType
          (ApplyTT @x0 @x4)
          (Prims.squash
           (FStar.Calc.calc_pack
            @u1
            x_5bca4130c6edf04850a4f9c0885fe535_1
            (Prims.Cons
             @u1
             (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)
             (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u1)
             (Prims.Cons
              @u1
              (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)
              (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u1)
              (Prims.Cons
               @u1
               (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)
               (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u1)
               (Prims.Cons
                @u1
                (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)
                (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u1)
                (Prims.Nil @u1 (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1))))))
            (FStar.Seq.Permutation.foldm_snoc
             @u1
             x_5bca4130c6edf04850a4f9c0885fe535_1
             x_d431fd1c972d1e107ea9d86dc99fa389_2
             x_0d9ab9830835880191407bb5cc1b5eb2_3
             (FStar.Seq.Base.append
              @u1
              x_5bca4130c6edf04850a4f9c0885fe535_1
              x_3bcca05110ed65b11fd8f63d3f24ed27_4
              x_3bcca05110ed65b11fd8f63d3f24ed27_5))
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1)
                 x_5bca4130c6edf04850a4f9c0885fe535_1)
                x_d431fd1c972d1e107ea9d86dc99fa389_2)
               x_0d9ab9830835880191407bb5cc1b5eb2_3)
              (FStar.Seq.Permutation.foldm_snoc
               @u1
               x_5bca4130c6edf04850a4f9c0885fe535_1
               x_d431fd1c972d1e107ea9d86dc99fa389_2
               x_0d9ab9830835880191407bb5cc1b5eb2_3
               x_3bcca05110ed65b11fd8f63d3f24ed27_4))
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1)
                  x_5bca4130c6edf04850a4f9c0885fe535_1)
                 x_d431fd1c972d1e107ea9d86dc99fa389_2)
                x_0d9ab9830835880191407bb5cc1b5eb2_3)
               @x2)
              (FStar.Seq.Permutation.foldm_snoc
               @u1
               x_5bca4130c6edf04850a4f9c0885fe535_1
               x_d431fd1c972d1e107ea9d86dc99fa389_2
               x_0d9ab9830835880191407bb5cc1b5eb2_3
               @x3)))))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6 @u1 @x2 @x3)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6))




















; _: unit   -> squash (calc_pack [             (fun x22 y23 -> eq.eq x22 y23 <: prop);             (fun x20 y21 -> eq.eq x20 y21 <: prop);             (fun x18 y19 -> eq.eq x18 y19 <: prop);             (fun x16 y17 -> eq.eq x16 y17 <: prop);             fun x14 y15 -> eq.eq x14 y15 <: prop           ]           (foldm_snoc m (append s1 s2))           (m.mult (foldm_snoc m s1) (foldm_snoc m s2)))
(declare-fun Tm_arrow_a77d26abc47b01f56b94b352429602c7 (Universe) Term)
; kinding_Tm_arrow_a77d26abc47b01f56b94b352429602c7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Seq.Permutation.fst(304,4-330,8)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_a77d26abc47b01f56b94b352429602c7 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_a77d26abc47b01f56b94b352429602c7 @u0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_a77d26abc47b01f56b94b352429602c7))
  :named kinding_Tm_arrow_a77d26abc47b01f56b94b352429602c7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Seq.Permutation.fst(304,4-330,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a77d26abc47b01f56b94b352429602c7 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a77d26abc47b01f56b94b352429602c7 @u2)))
    :qid FStar.Seq.Permutation_pre_typing_Tm_arrow_a77d26abc47b01f56b94b352429602c7))
  :named FStar.Seq.Permutation_pre_typing_Tm_arrow_a77d26abc47b01f56b94b352429602c7))
; interpretation_Tm_arrow_a77d26abc47b01f56b94b352429602c7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Seq.Permutation.fst(304,4-330,8)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a77d26abc47b01f56b94b352429602c7 @u1))
     (and
      ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Seq.Permutation.fst(304,4-330,8)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.unit)
         (HasType
          (ApplyTT @x0 @x2)
          (Prims.squash
           (FStar.Calc.calc_pack
            @u1
            x_5bca4130c6edf04850a4f9c0885fe535_1
            (Prims.Cons
             @u1
             (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)
             (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u1)
             (Prims.Cons
              @u1
              (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)
              (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u1)
              (Prims.Cons
               @u1
               (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)
               (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u1)
               (Prims.Cons
                @u1
                (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)
                (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u1)
                (Prims.Cons
                 @u1
                 (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)
                 (Tm_abs_03fbc9d6ef659578fb6fe72a8dd76fc0 @u1)
                 (Prims.Nil @u1 (FStar.Preorder.relation @u1 x_5bca4130c6edf04850a4f9c0885fe535_1)))))))
            (FStar.Seq.Permutation.foldm_snoc
             @u1
             x_5bca4130c6edf04850a4f9c0885fe535_1
             x_d431fd1c972d1e107ea9d86dc99fa389_2
             x_0d9ab9830835880191407bb5cc1b5eb2_3
             (FStar.Seq.Base.append
              @u1
              x_5bca4130c6edf04850a4f9c0885fe535_1
              x_3bcca05110ed65b11fd8f63d3f24ed27_4
              x_3bcca05110ed65b11fd8f63d3f24ed27_5))
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1)
                 x_5bca4130c6edf04850a4f9c0885fe535_1)
                x_d431fd1c972d1e107ea9d86dc99fa389_2)
               x_0d9ab9830835880191407bb5cc1b5eb2_3)
              (FStar.Seq.Permutation.foldm_snoc
               @u1
               x_5bca4130c6edf04850a4f9c0885fe535_1
               x_d431fd1c972d1e107ea9d86dc99fa389_2
               x_0d9ab9830835880191407bb5cc1b5eb2_3
               x_3bcca05110ed65b11fd8f63d3f24ed27_4))
             (FStar.Seq.Permutation.foldm_snoc
              @u1
              x_5bca4130c6edf04850a4f9c0885fe535_1
              x_d431fd1c972d1e107ea9d86dc99fa389_2
              x_0d9ab9830835880191407bb5cc1b5eb2_3
              x_3bcca05110ed65b11fd8f63d3f24ed27_5))))))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_a77d26abc47b01f56b94b352429602c7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a77d26abc47b01f56b94b352429602c7 @u1)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_a77d26abc47b01f56b94b352429602c7))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_a77d26abc47b01f56b94b352429602c7))


































; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       eq.eq (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.append s1 s2))
;         (m.mult (FStar.Seq.Permutation.foldm_snoc m s1) (FStar.Seq.Permutation.foldm_snoc m s2)) ==>
;       p pure_result) ==>
;   (forall (pure_result: Prims.unit).
;       (forall (x: a). {:pattern eq.eq x x} eq.eq x x) /\
;       (forall (x: a) (y: a). {:pattern eq.eq x y} eq.eq x y ==> eq.eq y x) /\
;       (forall (x: a) (y: a) (z: a). {:pattern eq.eq x y; eq.eq y z}
;           eq.eq x y /\ eq.eq y z ==> eq.eq x z) ==>
;       (forall (pure_result: Prims.unit).
;           (forall (x: a) (y: a). {:pattern m.mult x y} eq.eq (m.mult x y) (m.mult y x)) /\
;           (forall (x: a) (y: a) (z: a). {:pattern m.mult x (m.mult y z)}
;               eq.eq (m.mult x (m.mult y z)) (m.mult (m.mult x y) z)) /\
;           (forall (x: a). {:pattern m.mult x m.unit} eq.eq (m.mult x m.unit) x) ==>
;           (forall (k: Prims.pure_post Prims.unit).
;               (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;               (FStar.Seq.Base.length s2 = 0 == true ==>
;                 FStar.Seq.Base.equal (FStar.Seq.Base.append s1 s2) s1 /\
;                 (forall (pure_result: Prims.unit).
;                     FStar.Seq.Base.equal (FStar.Seq.Base.append s1 s2) s1 ==> k pure_result)) /\
;               (~(FStar.Seq.Base.length s2 = 0 = true) ==>
;                 (forall (b: Prims.bool).
;                     FStar.Seq.Base.length s2 = 0 == b ==>
;                     FStar.Seq.Base.length s2 <> 0 /\
;                     (forall (any_result: FStar.Seq.Base.seq a).
;                         s2 == any_result ==>
;                         (forall (any_result:
;                             r:
;                             (FStar.Seq.Base.seq a & a)
;                               { s2 ==
;                                 FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                                   (FStar.Pervasives.Native.snd r) }).
;                             FStar.Seq.Properties.un_snoc s2 == any_result ==>
;                             (forall (b: FStar.Seq.Base.seq a) (b: a).
;                                 any_result == (b, b) ==>
;                                 (forall (_: Prims.unit).
;                                     (* - Could not prove post-condition *)
;                                     (forall (_: Prims.unit).
;                                         (* - Could not prove post-condition *)
;                                         forall (_: Prims.unit).
;                                           (* - Could not prove post-condition *)
;                                           (forall (_: Prims.unit).
;                                               (* - Could not prove post-condition *)
;                                               (forall (_: Prims.unit).
;                                                   (* - Could not prove post-condition *)
;                                                   forall (_: Prims.unit).
;                                                     (* - Could not prove post-condition *)
;                                                     FStar.Seq.Base.equal (FStar.Seq.Base.append s1
;                                                           s2)
;                                                       (FStar.Seq.Properties.snoc (FStar.Seq.Base.append
;                                                               s1
;                                                               b)
;                                                           b) /\
;                                                     (forall (pure_result: Prims.unit).
;                                                         FStar.Seq.Base.equal (FStar.Seq.Base.append s1
;                                                               s2)
;                                                           (FStar.Seq.Properties.snoc (FStar.Seq.Base.append
;                                                                   s1
;                                                                   b)
;                                                               b) ==>
;                                                         eq.eq (FStar.Seq.Permutation.foldm_snoc m
;                                                               (FStar.Seq.Base.append s1 s2))
;                                                           (FStar.Seq.Permutation.foldm_snoc m
;                                                               (FStar.Seq.Properties.snoc (FStar.Seq.Base.append
;                                                                       s1
;                                                                       b)
;                                                                   b)))) /\
;                                               (forall (any_result:
;                                                   (_: Prims.unit
;                                                       -> Prims.squash (FStar.Calc.calc_pack [
;                                                                 fun x14 y15 ->
;                                                                   eq.eq x14 y15 <: Prims.prop
;                                                               ]
;                                                               (FStar.Seq.Permutation.foldm_snoc m
;                                                                   (FStar.Seq.Base.append s1 s2))
;                                                               (FStar.Seq.Permutation.foldm_snoc m
;                                                                   (FStar.Seq.Properties.snoc (FStar.Seq.Base.append
;                                                                           s1
;                                                                           b)
;                                                                       b)))))
;                                                   (_: Prims.unit).
;                                                   (* - Could not prove post-condition *)
;                                                   FStar.Seq.Base.length s2 <> 0 /\
;                                                   (forall (any_result: FStar.Seq.Base.seq a).
;                                                       s2 == any_result ==>
;                                                       (forall (pure_result: Prims.unit).
;                                                           FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc
;                                                                 (FStar.Seq.Base.append s1 s2)) ==
;                                                           FStar.Seq.Base.append s1
;                                                             (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc
;                                                                     s2)) ==>
;                                                           FStar.Seq.Base.length (FStar.Seq.Base.append
;                                                                 s1
;                                                                 s2) <>
;                                                           0 /\
;                                                           (forall (return_val:
;                                                               s:
;                                                               FStar.Seq.Base.seq a
;                                                                 {FStar.Seq.Base.length s <> 0}).
;                                                               return_val ==
;                                                               FStar.Seq.Base.append s1 s2 ==>
;                                                               (forall (any_result:
;                                                                   r:
;                                                                   (FStar.Seq.Base.seq a & a)
;                                                                     { FStar.Seq.Base.append s1 s2 ==
;                                                                       FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst
;                                                                             r)
;                                                                         (FStar.Pervasives.Native.snd
;                                                                             r) }).
;                                                                   FStar.Seq.Properties.un_snoc (FStar.Seq.Base.append
;                                                                         s1
;                                                                         s2) ==
;                                                                   any_result ==>
;                                                                   (forall (return_val:
;                                                                       r:
;                                                                       (FStar.Seq.Base.seq a & a)
;                                                                         { FStar.Seq.Base.append s1
;                                                                             s2 ==
;                                                                           FStar.Seq.Properties.snoc (
;                                                                               FStar.Pervasives.Native.fst
;                                                                                 r)
;                                                                             (FStar.Pervasives.Native.snd
;                                                                                 r) }).
;                                                                       return_val ==
;                                                                       FStar.Seq.Properties.un_snoc (FStar.Seq.Base.append
;                                                                             s1
;                                                                             s2) ==>
;                                                                       FStar.Seq.Properties.un_snoc (FStar.Seq.Base.append
;                                                                             s1
;                                                                             s2) ==
;                                                                       return_val ==>
;                                                                       (forall (any_result:
;                                                                           FStar.Seq.Base.seq a).
;                                                                           FStar.Pervasives.Native.fst
;                                                                             (FStar.Seq.Properties.un_snoc
;                                                                                 (FStar.Seq.Base.append
;                                                                                     s1
;                                                                                     s2)) ==
;                                                                           any_result ==>
;                                                                           (forall (any_result:
;                                                                               Prims.prop).
;                                                                               FStar.Seq.Base.equal (FStar.Pervasives.Native.fst
;                                                                                     (FStar.Seq.Properties.un_snoc
;                                                                                         (FStar.Seq.Base.append
;                                                                                             s1
;                                                                                             s2)))
;                                                                                 (FStar.Seq.Base.append
;                                                                                     s1
;                                                                                     b) ==
;                                                                               any_result ==>
;                                                                               FStar.Seq.Base.equal (FStar.Pervasives.Native.fst
;                                                                                     (FStar.Seq.Properties.un_snoc
;                                                                                         (FStar.Seq.Base.append
;                                                                                             s1
;                                                                                             s2)))
;                                                                                 (FStar.Seq.Base.append
;                                                                                     s1
;                                                                                     b) /\
;                                                                               (forall (pure_result:
;                                                                                   Prims.unit).
;                                                                                   FStar.Seq.Base.equal
;                                                                                     (FStar.Pervasives.Native.fst
;                                                                                         (FStar.Seq.Properties.un_snoc
;                                                                                             (FStar.Seq.Base.append
;                                                                                                 s1
;                                                                                                 s2))
;                                                                                     )
;                                                                                     (FStar.Seq.Base.append
;                                                                                         s1
;                                                                                         b) ==>
;                                                                                   eq.eq (FStar.Seq.Permutation.foldm_snoc
;                                                                                         m
;                                                                                         (FStar.Seq.Properties.snoc
;                                                                                             (FStar.Seq.Base.append
;                                                                                                 s1
;                                                                                                 b)
;                                                                                             b))
;                                                                                     (m.mult b
;                                                                                         (FStar.Seq.Permutation.foldm_snoc
;                                                                                             m
;                                                                                             (FStar.Seq.Base.append
;                                                                                                 s1
;                                                                                                 b)))
;                                                                               )))))))))) /\
;                                           (forall (any_result:
;                                               (_: Prims.unit
;                                                   -> Prims.squash (FStar.Calc.calc_pack [
;                                                             (fun x16 y17 ->
;                                                                 eq.eq x16 y17 <: Prims.prop);
;                                                             fun x14 y15 ->
;                                                               eq.eq x14 y15 <: Prims.prop
;                                                           ]
;                                                           (FStar.Seq.Permutation.foldm_snoc m
;                                                               (FStar.Seq.Base.append s1 s2))
;                                                           (m.mult b
;                                                               (FStar.Seq.Permutation.foldm_snoc m
;                                                                   (FStar.Seq.Base.append s1 b))))))
;                                               (_: Prims.unit).
;                                               (* - Could not prove post-condition *)
;                                               FStar.Seq.Base.length b << FStar.Seq.Base.length s2 /\
;                                               (forall (any_result: FStar.Seq.Base.seq a).
;                                                   b == any_result ==>
;                                                   (forall (pure_result: Prims.unit).
;                                                       eq.eq (FStar.Seq.Permutation.foldm_snoc m
;                                                             (FStar.Seq.Base.append s1 b))
;                                                         (m.mult (FStar.Seq.Permutation.foldm_snoc m
;                                                                 s1)
;                                                             (FStar.Seq.Permutation.foldm_snoc m b)) ==>
;                                                       eq.eq b b /\
;                                                       eq.eq (FStar.Seq.Permutation.foldm_snoc m
;                                                             (FStar.Seq.Base.append s1 b))
;                                                         (m.mult (FStar.Seq.Permutation.foldm_snoc m
;                                                                 s1)
;                                                             (FStar.Seq.Permutation.foldm_snoc m b)))
;                                               ))) /\
;                                     (forall (any_result:
;                                         (_: Prims.unit
;                                             -> Prims.squash (FStar.Calc.calc_pack [
;                                                       (fun x20 y21 -> eq.eq x20 y21 <: Prims.prop);
;                                                       (fun x18 y19 -> eq.eq x18 y19 <: Prims.prop);
;                                                       (fun x16 y17 -> eq.eq x16 y17 <: Prims.prop);
;                                                       fun x14 y15 -> eq.eq x14 y15 <: Prims.prop
;                                                     ]
;                                                     (FStar.Seq.Permutation.foldm_snoc m
;                                                         (FStar.Seq.Base.append s1 s2))
;                                                     (m.mult (FStar.Seq.Permutation.foldm_snoc m s1)
;                                                         (m.mult b
;                                                             (FStar.Seq.Permutation.foldm_snoc m b)))
;                                                 )))
;                                         (_: Prims.unit).
;                                         (* - Could not prove post-condition *)
;                                         eq.eq (m.mult (FStar.Seq.Permutation.foldm_snoc m s1)
;                                               (m.mult b (FStar.Seq.Permutation.foldm_snoc m b)))
;                                           (m.mult (FStar.Seq.Permutation.foldm_snoc m s1)
;                                               (FStar.Seq.Permutation.foldm_snoc m s2)))) /\
;                                 (forall (any_result:
;                                     (_: Prims.unit
;                                         -> Prims.squash (FStar.Calc.calc_pack [
;                                                   (fun x22 y23 -> eq.eq x22 y23 <: Prims.prop);
;                                                   (fun x20 y21 -> eq.eq x20 y21 <: Prims.prop);
;                                                   (fun x18 y19 -> eq.eq x18 y19 <: Prims.prop);
;                                                   (fun x16 y17 -> eq.eq x16 y17 <: Prims.prop);
;                                                   fun x14 y15 -> eq.eq x14 y15 <: Prims.prop
;                                                 ]
;                                                 (FStar.Seq.Permutation.foldm_snoc m
;                                                     (FStar.Seq.Base.append s1 s2))
;                                                 (m.mult (FStar.Seq.Permutation.foldm_snoc m s1)
;                                                     (FStar.Seq.Permutation.foldm_snoc m s2))))).
;                                     FStar.Range.labeled FStar.Calc.fsti(80,37-80,50)
;                                       "Could not prove that this calc-chain is compatible"
;                                       (forall (x: a) (y: a).
;                                           (exists (w: a).
;                                               (exists (w: a).
;                                                   (exists (w: a).
;                                                       (exists (w: a).
;                                                           (exists (w: a). x == w /\ eq.eq w w) /\
;                                                           eq.eq w w) /\ eq.eq w w) /\ eq.eq w w) /\
;                                               eq.eq w y) ==>
;                                           eq.eq x y) /\
;                                     (forall (pure_result: Prims.unit).
;                                         eq.eq (FStar.Seq.Permutation.foldm_snoc m
;                                               (FStar.Seq.Base.append s1 s2))
;                                           (m.mult (FStar.Seq.Permutation.foldm_snoc m s1)
;                                               (FStar.Seq.Permutation.foldm_snoc m s2)) ==>
;                                         k pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec foldm_snoc_append’
(push) ;; push{0
; <fuel='1' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Seq.Permutation.fst(304,4-330,8); use=FStar.Seq.Permutation.fst(304,4-330,8)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(304,4-330,8)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Seq.Permutation.fst(301,13-302,63); use=FStar.Seq.Permutation.fst(304,4-330,8)
           (or
            label_2
            ;; def=FStar.Seq.Permutation.fst(301,13-302,63); use=FStar.Seq.Permutation.fst(304,4-330,8)
            (Valid
             ;; def=FStar.Seq.Permutation.fst(301,13-302,63); use=FStar.Seq.Permutation.fst(304,4-330,8)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                 x_5bca4130c6edf04850a4f9c0885fe535_1)
                x_d431fd1c972d1e107ea9d86dc99fa389_2)
               (FStar.Seq.Permutation.foldm_snoc
                uu___1850
                x_5bca4130c6edf04850a4f9c0885fe535_1
                x_d431fd1c972d1e107ea9d86dc99fa389_2
                x_0d9ab9830835880191407bb5cc1b5eb2_3
                (FStar.Seq.Base.append
                 uu___1850
                 x_5bca4130c6edf04850a4f9c0885fe535_1
                 x_3bcca05110ed65b11fd8f63d3f24ed27_4
                 x_3bcca05110ed65b11fd8f63d3f24ed27_5)))
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1850)
                   x_5bca4130c6edf04850a4f9c0885fe535_1)
                  x_d431fd1c972d1e107ea9d86dc99fa389_2)
                 x_0d9ab9830835880191407bb5cc1b5eb2_3)
                (FStar.Seq.Permutation.foldm_snoc
                 uu___1850
                 x_5bca4130c6edf04850a4f9c0885fe535_1
                 x_d431fd1c972d1e107ea9d86dc99fa389_2
                 x_0d9ab9830835880191407bb5cc1b5eb2_3
                 x_3bcca05110ed65b11fd8f63d3f24ed27_4))
               (FStar.Seq.Permutation.foldm_snoc
                uu___1850
                x_5bca4130c6edf04850a4f9c0885fe535_1
                x_d431fd1c972d1e107ea9d86dc99fa389_2
                x_0d9ab9830835880191407bb5cc1b5eb2_3
                x_3bcca05110ed65b11fd8f63d3f24ed27_5))))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(304,4-330,8)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(304,4-330,8)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(304,4-330,8)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(304,4-330,8)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(304,7-304,19)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.unit)
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,10-30,57); use=FStar.Seq.Permutation.fst(304,7-304,19)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 x_5bca4130c6edf04850a4f9c0885fe535_1)
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,45-30,56); use=FStar.Seq.Permutation.fst(304,7-304,19)
             (Valid
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,45-30,56); use=FStar.Seq.Permutation.fst(304,7-304,19)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                  x_5bca4130c6edf04850a4f9c0885fe535_1)
                 x_d431fd1c972d1e107ea9d86dc99fa389_2)
                @x2)
               @x2)))
            :pattern
             ((ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                  x_5bca4130c6edf04850a4f9c0885fe535_1)
                 x_d431fd1c972d1e107ea9d86dc99fa389_2)
                @x2)
               @x2))
            :qid @query.3))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,10-31,75); use=FStar.Seq.Permutation.fst(304,7-304,19)
          (forall ((@x2 Term) (@x3 Term))
           (! (implies
             (and
              (HasType @x2 x_5bca4130c6edf04850a4f9c0885fe535_1)
              (HasType @x3 x_5bca4130c6edf04850a4f9c0885fe535_1)
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,47-31,58); use=FStar.Seq.Permutation.fst(304,7-304,19)
              (Valid
               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,47-31,58); use=FStar.Seq.Permutation.fst(304,7-304,19)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                   x_5bca4130c6edf04850a4f9c0885fe535_1)
                  x_d431fd1c972d1e107ea9d86dc99fa389_2)
                 @x2)
                @x3)))
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,63-31,74); use=FStar.Seq.Permutation.fst(304,7-304,19)
             (Valid
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,63-31,74); use=FStar.Seq.Permutation.fst(304,7-304,19)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                  x_5bca4130c6edf04850a4f9c0885fe535_1)
                 x_d431fd1c972d1e107ea9d86dc99fa389_2)
                @x3)
               @x2)))
            :pattern
             ((ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                  x_5bca4130c6edf04850a4f9c0885fe535_1)
                 x_d431fd1c972d1e107ea9d86dc99fa389_2)
                @x2)
               @x3))
            :qid @query.4))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,10-32,101); use=FStar.Seq.Permutation.fst(304,7-304,19)
          (forall ((@x2 Term) (@x3 Term) (@x4 Term))
           (! (implies
             (and
              (HasType @x2 x_5bca4130c6edf04850a4f9c0885fe535_1)
              (HasType @x3 x_5bca4130c6edf04850a4f9c0885fe535_1)
              (HasType @x4 x_5bca4130c6edf04850a4f9c0885fe535_1)
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,57-32,68); use=FStar.Seq.Permutation.fst(304,7-304,19)
              (Valid
               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,57-32,68); use=FStar.Seq.Permutation.fst(304,7-304,19)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                   x_5bca4130c6edf04850a4f9c0885fe535_1)
                  x_d431fd1c972d1e107ea9d86dc99fa389_2)
                 @x2)
                @x3))
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,72-32,83); use=FStar.Seq.Permutation.fst(304,7-304,19)
              (Valid
               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,72-32,83); use=FStar.Seq.Permutation.fst(304,7-304,19)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                   x_5bca4130c6edf04850a4f9c0885fe535_1)
                  x_d431fd1c972d1e107ea9d86dc99fa389_2)
                 @x3)
                @x4)))
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,89-32,100); use=FStar.Seq.Permutation.fst(304,7-304,19)
             (Valid
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,89-32,100); use=FStar.Seq.Permutation.fst(304,7-304,19)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                  x_5bca4130c6edf04850a4f9c0885fe535_1)
                 x_d431fd1c972d1e107ea9d86dc99fa389_2)
                @x2)
               @x4)))
            :pattern
             ((ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                  x_5bca4130c6edf04850a4f9c0885fe535_1)
                 x_d431fd1c972d1e107ea9d86dc99fa389_2)
                @x2)
               @x3)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                  x_5bca4130c6edf04850a4f9c0885fe535_1)
                 x_d431fd1c972d1e107ea9d86dc99fa389_2)
                @x3)
               @x4))
            :qid @query.5)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(305,4-305,20)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=FStar.Seq.Permutation.fst(246,10-246,78); use=FStar.Seq.Permutation.fst(305,4-305,20)
             (forall ((@x3 Term) (@x4 Term))
              (! (implies
                (and
                 (HasType @x3 x_5bca4130c6edf04850a4f9c0885fe535_1)
                 (HasType @x4 x_5bca4130c6edf04850a4f9c0885fe535_1))
                ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(305,4-305,20)
                (Valid
                 ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(305,4-305,20)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                     x_5bca4130c6edf04850a4f9c0885fe535_1)
                    x_d431fd1c972d1e107ea9d86dc99fa389_2)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1850)
                        x_5bca4130c6edf04850a4f9c0885fe535_1)
                       x_d431fd1c972d1e107ea9d86dc99fa389_2)
                      x_0d9ab9830835880191407bb5cc1b5eb2_3)
                     @x3)
                    @x4))
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1850)
                       x_5bca4130c6edf04850a4f9c0885fe535_1)
                      x_d431fd1c972d1e107ea9d86dc99fa389_2)
                     x_0d9ab9830835880191407bb5cc1b5eb2_3)
                    @x4)
                   @x3))))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1850)
                      x_5bca4130c6edf04850a4f9c0885fe535_1)
                     x_d431fd1c972d1e107ea9d86dc99fa389_2)
                    x_0d9ab9830835880191407bb5cc1b5eb2_3)
                   @x3)
                  @x4))
               :qid @query.7))
             ;; def=FStar.Seq.Permutation.fst(247,10-247,113); use=FStar.Seq.Permutation.fst(305,4-305,20)
             (forall ((@x3 Term) (@x4 Term) (@x5 Term))
              (! (implies
                (and
                 (HasType @x3 x_5bca4130c6edf04850a4f9c0885fe535_1)
                 (HasType @x4 x_5bca4130c6edf04850a4f9c0885fe535_1)
                 (HasType @x5 x_5bca4130c6edf04850a4f9c0885fe535_1))
                ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(305,4-305,20)
                (Valid
                 ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(305,4-305,20)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                     x_5bca4130c6edf04850a4f9c0885fe535_1)
                    x_d431fd1c972d1e107ea9d86dc99fa389_2)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1850)
                        x_5bca4130c6edf04850a4f9c0885fe535_1)
                       x_d431fd1c972d1e107ea9d86dc99fa389_2)
                      x_0d9ab9830835880191407bb5cc1b5eb2_3)
                     @x3)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1850)
                         x_5bca4130c6edf04850a4f9c0885fe535_1)
                        x_d431fd1c972d1e107ea9d86dc99fa389_2)
                       x_0d9ab9830835880191407bb5cc1b5eb2_3)
                      @x4)
                     @x5)))
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1850)
                       x_5bca4130c6edf04850a4f9c0885fe535_1)
                      x_d431fd1c972d1e107ea9d86dc99fa389_2)
                     x_0d9ab9830835880191407bb5cc1b5eb2_3)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1850)
                         x_5bca4130c6edf04850a4f9c0885fe535_1)
                        x_d431fd1c972d1e107ea9d86dc99fa389_2)
                       x_0d9ab9830835880191407bb5cc1b5eb2_3)
                      @x3)
                     @x4))
                   @x5))))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1850)
                      x_5bca4130c6edf04850a4f9c0885fe535_1)
                     x_d431fd1c972d1e107ea9d86dc99fa389_2)
                    x_0d9ab9830835880191407bb5cc1b5eb2_3)
                   @x3)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1850)
                       x_5bca4130c6edf04850a4f9c0885fe535_1)
                      x_d431fd1c972d1e107ea9d86dc99fa389_2)
                     x_0d9ab9830835880191407bb5cc1b5eb2_3)
                    @x4)
                   @x5)))
               :qid @query.8))
             ;; def=FStar.Seq.Permutation.fst(248,10-248,75); use=FStar.Seq.Permutation.fst(305,4-305,20)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 x_5bca4130c6edf04850a4f9c0885fe535_1)
                ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(305,4-305,20)
                (Valid
                 ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(305,4-305,20)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1850)
                     x_5bca4130c6edf04850a4f9c0885fe535_1)
                    x_d431fd1c972d1e107ea9d86dc99fa389_2)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1850)
                        x_5bca4130c6edf04850a4f9c0885fe535_1)
                       x_d431fd1c972d1e107ea9d86dc99fa389_2)
                      x_0d9ab9830835880191407bb5cc1b5eb2_3)
                     @x3)
                    (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit
                     uu___1850
                     x_5bca4130c6edf04850a4f9c0885fe535_1
                     x_d431fd1c972d1e107ea9d86dc99fa389_2
                     x_0d9ab9830835880191407bb5cc1b5eb2_3)))
                  @x3)))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1850)
                      x_5bca4130c6edf04850a4f9c0885fe535_1)
                     x_d431fd1c972d1e107ea9d86dc99fa389_2)
                    x_0d9ab9830835880191407bb5cc1b5eb2_3)
                   @x3)
                  (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit
                   uu___1850
                   x_5bca4130c6edf04850a4f9c0885fe535_1
                   x_d431fd1c972d1e107ea9d86dc99fa389_2
                   x_0d9ab9830835880191407bb5cc1b5eb2_3)))
               :qid @query.9)))
            ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Permutation.fst(304,4-330,8)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Permutation.fst(304,4-330,8)
                (forall ((@x4 Term))
                 (! (implies
                   ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Permutation.fst(304,4-330,8)
                   (Valid
                    ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Permutation.fst(304,4-330,8)
                    (ApplyTT @x0 @x4))
                   ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(304,4-330,8)
                   (Valid
                    ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(304,4-330,8)
                    (ApplyTT @x3 @x4)))
                  :weight 0
                  :pattern ((ApplyTT @x3 @x4))
                  :qid @query.11)))
               ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Permutation.fst(304,4-330,8)
               (and
                (implies
                 ;; def=FStar.Seq.Permutation.fst(306,7-306,24); use=FStar.Seq.Permutation.fst(306,7-306,24)
                 (=
                  (Prims.op_Equality
                   Prims.int
                   (FStar.Seq.Base.length
                    uu___1850
                    x_5bca4130c6edf04850a4f9c0885fe535_1
                    x_3bcca05110ed65b11fd8f63d3f24ed27_5)
                   (BoxInt 0))
                  (BoxBool true))
                 ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Permutation.fst(307,9-307,15)
                 (and
                  ;; def=FStar.Seq.Permutation.fst(307,16-307,49); use=FStar.Seq.Permutation.fst(307,9-307,15)
                  (or
                   label_3
                   ;; def=FStar.Seq.Permutation.fst(307,16-307,49); use=FStar.Seq.Permutation.fst(307,9-307,15)
                   (Valid
                    ;; def=FStar.Seq.Permutation.fst(307,16-307,49); use=FStar.Seq.Permutation.fst(307,9-307,15)
                    (FStar.Seq.Base.equal
                     uu___1850
                     x_5bca4130c6edf04850a4f9c0885fe535_1
                     (FStar.Seq.Base.append
                      uu___1850
                      x_5bca4130c6edf04850a4f9c0885fe535_1
                      x_3bcca05110ed65b11fd8f63d3f24ed27_4
                      x_3bcca05110ed65b11fd8f63d3f24ed27_5)
                     x_3bcca05110ed65b11fd8f63d3f24ed27_4)))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(307,9-307,15)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 Prims.unit)
                      ;; def=FStar.Seq.Permutation.fst(307,16-307,49); use=FStar.Seq.Permutation.fst(307,9-307,15)
                      (Valid
                       ;; def=FStar.Seq.Permutation.fst(307,16-307,49); use=FStar.Seq.Permutation.fst(307,9-307,15)
                       (FStar.Seq.Base.equal
                        uu___1850
                        x_5bca4130c6edf04850a4f9c0885fe535_1
                        (FStar.Seq.Base.append
                         uu___1850
                         x_5bca4130c6edf04850a4f9c0885fe535_1
                         x_3bcca05110ed65b11fd8f63d3f24ed27_4
                         x_3bcca05110ed65b11fd8f63d3f24ed27_5)
                        x_3bcca05110ed65b11fd8f63d3f24ed27_4)))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(307,9-307,15)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(307,9-307,15)
                      (ApplyTT @x3 @x4)))
                    :qid @query.12))))
                (implies
                 ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Permutation.fst(304,4-330,8)
                 (not
                  ;; def=FStar.Seq.Permutation.fst(306,7-306,24); use=FStar.Seq.Permutation.fst(306,7-306,24)
                  (=
                   (Prims.op_Equality
                    Prims.int
                    (FStar.Seq.Base.length
                     uu___1850
                     x_5bca4130c6edf04850a4f9c0885fe535_1
                     x_3bcca05110ed65b11fd8f63d3f24ed27_5)
                    (BoxInt 0))
                   (BoxBool true)))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(304,4-330,8)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.bool)
                     ;; def=FStar.Seq.Permutation.fst(306,7-330,8); use=FStar.Seq.Permutation.fst(306,7-330,8)
                     (=
                      (Prims.op_Equality
                       Prims.int
                       (FStar.Seq.Base.length
                        uu___1850
                        x_5bca4130c6edf04850a4f9c0885fe535_1
                        x_3bcca05110ed65b11fd8f63d3f24ed27_5)
                       (BoxInt 0))
                      @x4))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(304,4-330,8)
                    (and
                     ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(309,34-309,36)
                     (or
                      label_4
                      ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(309,34-309,36)
                      (not
                       (=
                        (FStar.Seq.Base.length
                         uu___1850
                         x_5bca4130c6edf04850a4f9c0885fe535_1
                         x_3bcca05110ed65b11fd8f63d3f24ed27_5)
                        (BoxInt 0))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(304,4-330,8)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType
                          @x5
                          (FStar.Seq.Base.seq uu___1850 x_5bca4130c6edf04850a4f9c0885fe535_1))
                         ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Permutation.fst(304,4-330,8)
                         (= x_3bcca05110ed65b11fd8f63d3f24ed27_5 @x5))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(304,4-330,8)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (Tm_refine_fd991defdef199071b9302794e1e4d39 uu___1850))
                            ;; def=FStar.Seq.Permutation.fst(309,10-309,36); use=FStar.Seq.Permutation.fst(309,10-309,36)
                            (=
                             (FStar.Seq.Properties.un_snoc
                              uu___1850
                              x_5bca4130c6edf04850a4f9c0885fe535_1
                              x_3bcca05110ed65b11fd8f63d3f24ed27_5)
                             @x6))
                           ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(304,4-330,8)
                           (forall ((@x7 Term))
                            (! (implies
                              (HasType
                               @x7
                               (FStar.Seq.Base.seq uu___1850 x_5bca4130c6edf04850a4f9c0885fe535_1))
                              ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(304,4-330,8)
                              (forall ((@x8 Term))
                               (! (implies
                                 (and
                                  (HasType @x8 x_5bca4130c6edf04850a4f9c0885fe535_1)
                                  ;; def=FStar.Seq.Permutation.fst(309,10-309,19); use=FStar.Seq.Permutation.fst(309,10-309,19)
                                  (=
                                   @x6
                                   (FStar.Pervasives.Native.Mktuple2
                                    uu___1850
                                    uu___1850
                                    (FStar.Seq.Base.seq
                                     uu___1850
                                     x_5bca4130c6edf04850a4f9c0885fe535_1)
                                    x_5bca4130c6edf04850a4f9c0885fe535_1
                                    @x7
                                    @x8)))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                 (and
                                  ;; def=FStar.Seq.Permutation.fst(304,4-330,8); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                  (forall ((@x9 Term))
                                   (! (implies
                                     (HasType @x9 Prims.unit)
                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                     (and
                                      ;; def=FStar.Seq.Permutation.fst(310,6-330,7); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                      (forall ((@x10 Term))
                                       (! (implies
                                         (HasType @x10 Prims.unit)
                                         ;; def=FStar.Seq.Permutation.fst(310,6-330,7); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                         (forall ((@x11 Term))
                                          (! (implies
                                            (HasType @x11 Prims.unit)
                                            ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                            (and
                                             ;; def=FStar.Seq.Permutation.fst(310,6-330,7); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                             (forall ((@x12 Term))
                                              (! (implies
                                                (HasType @x12 Prims.unit)
                                                ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                                (and
                                                 ;; def=FStar.Seq.Permutation.fst(310,6-330,7); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                                 (forall ((@x13 Term))
                                                  (! (implies
                                                    (HasType @x13 Prims.unit)
                                                    ;; def=FStar.Seq.Permutation.fst(310,6-330,7); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                                    (forall ((@x14 Term))
                                                     (! (implies
                                                       (HasType @x14 Prims.unit)
                                                       ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Permutation.fst(313,18-313,24)
                                                       (and
                                                        ;; def=FStar.Seq.Permutation.fst(313,25-314,57); use=FStar.Seq.Permutation.fst(313,18-313,24)
                                                        (or
                                                         label_5
                                                         ;; def=FStar.Seq.Permutation.fst(313,25-314,57); use=FStar.Seq.Permutation.fst(313,18-313,24)
                                                         (Valid
                                                          ;; def=FStar.Seq.Permutation.fst(313,25-314,57); use=FStar.Seq.Permutation.fst(313,18-313,24)
                                                          (FStar.Seq.Base.equal
                                                           uu___1850
                                                           x_5bca4130c6edf04850a4f9c0885fe535_1
                                                           (FStar.Seq.Base.append
                                                            uu___1850
                                                            x_5bca4130c6edf04850a4f9c0885fe535_1
                                                            x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                            x_3bcca05110ed65b11fd8f63d3f24ed27_5)
                                                           (FStar.Seq.Properties.snoc
                                                            uu___1850
                                                            x_5bca4130c6edf04850a4f9c0885fe535_1
                                                            (FStar.Seq.Base.append
                                                             uu___1850
                                                             x_5bca4130c6edf04850a4f9c0885fe535_1
                                                             x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                             @x7)
                                                            @x8))))
                                                        ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(313,18-313,24)
                                                        (forall ((@x15 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType @x15 Prims.unit)
                                                            ;; def=FStar.Seq.Permutation.fst(313,25-314,57); use=FStar.Seq.Permutation.fst(313,18-313,24)
                                                            (Valid
                                                             ;; def=FStar.Seq.Permutation.fst(313,25-314,57); use=FStar.Seq.Permutation.fst(313,18-313,24)
                                                             (FStar.Seq.Base.equal
                                                              uu___1850
                                                              x_5bca4130c6edf04850a4f9c0885fe535_1
                                                              (FStar.Seq.Base.append
                                                               uu___1850
                                                               x_5bca4130c6edf04850a4f9c0885fe535_1
                                                               x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                               x_3bcca05110ed65b11fd8f63d3f24ed27_5)
                                                              (FStar.Seq.Properties.snoc
                                                               uu___1850
                                                               x_5bca4130c6edf04850a4f9c0885fe535_1
                                                               (FStar.Seq.Base.append
                                                                uu___1850
                                                                x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                @x7)
                                                               @x8))))
                                                           ;; def=FStar.Seq.Permutation.fst(313,8-313,15); use=FStar.Seq.Permutation.fst(313,18-314,57)
                                                           (or
                                                            label_6
                                                            ;; def=FStar.Seq.Permutation.fst(313,8-313,15); use=FStar.Seq.Permutation.fst(313,18-314,57)
                                                            (Valid
                                                             ;; def=FStar.Seq.Permutation.fst(313,8-313,15); use=FStar.Seq.Permutation.fst(313,18-314,57)
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                  uu___1850)
                                                                 x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                                x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                               (FStar.Seq.Permutation.foldm_snoc
                                                                uu___1850
                                                                x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                                x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                                (FStar.Seq.Base.append
                                                                 uu___1850
                                                                 x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                 x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                 x_3bcca05110ed65b11fd8f63d3f24ed27_5)))
                                                              (FStar.Seq.Permutation.foldm_snoc
                                                               uu___1850
                                                               x_5bca4130c6edf04850a4f9c0885fe535_1
                                                               x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                               x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                               (FStar.Seq.Properties.snoc
                                                                uu___1850
                                                                x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                (FStar.Seq.Base.append
                                                                 uu___1850
                                                                 x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                 x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                 @x7)
                                                                @x8))))))
                                                          :qid @query.24))))
                                                      :qid @query.23)))
                                                   :qid @query.22))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                                 (forall ((@x13 Term))
                                                  (! (implies
                                                    (HasType
                                                     @x13
                                                     (Tm_arrow_262f1b52bc66202407e0fa532eca60c1
                                                      uu___1850
                                                      @x7
                                                      @x8))
                                                    ;; def=FStar.Seq.Permutation.fst(310,6-330,7); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                                    (forall ((@x14 Term))
                                                     (! (implies
                                                       (HasType @x14 Prims.unit)
                                                       ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                       (and
                                                        ;; def=FStar.Seq.Permutation.fst(293,61-293,79); use=FStar.Seq.Permutation.fst(317,34-317,36)
                                                        (or
                                                         label_7
                                                         ;; def=FStar.Seq.Permutation.fst(293,61-293,79); use=FStar.Seq.Permutation.fst(317,34-317,36)
                                                         (not
                                                          (=
                                                           (FStar.Seq.Base.length
                                                            uu___1850
                                                            x_5bca4130c6edf04850a4f9c0885fe535_1
                                                            x_3bcca05110ed65b11fd8f63d3f24ed27_5)
                                                           (BoxInt 0))))
                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                        (forall ((@x15 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType
                                                             @x15
                                                             (FStar.Seq.Base.seq
                                                              uu___1850
                                                              x_5bca4130c6edf04850a4f9c0885fe535_1))
                                                            ;; def=FStar.Seq.Permutation.fst(293,49-299,54); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                            (=
                                                             x_3bcca05110ed65b11fd8f63d3f24ed27_5
                                                             @x15))
                                                           ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(317,10-317,30)
                                                           (forall ((@x16 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x16 Prims.unit)
                                                               ;; def=FStar.Seq.Permutation.fst(294,10-294,80); use=FStar.Seq.Permutation.fst(317,10-317,30)
                                                               (=
                                                                (FStar.Pervasives.Native.fst
                                                                 uu___1850
                                                                 uu___1850
                                                                 (FStar.Seq.Base.seq
                                                                  uu___1850
                                                                  x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                                 x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                 (FStar.Seq.Properties.un_snoc
                                                                  uu___1850
                                                                  x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                  (FStar.Seq.Base.append
                                                                   uu___1850
                                                                   x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                   x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                   x_3bcca05110ed65b11fd8f63d3f24ed27_5)))
                                                                (FStar.Seq.Base.append
                                                                 uu___1850
                                                                 x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                 x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                 (FStar.Pervasives.Native.fst
                                                                  uu___1850
                                                                  uu___1850
                                                                  (FStar.Seq.Base.seq
                                                                   uu___1850
                                                                   x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                                  x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                  (FStar.Seq.Properties.un_snoc
                                                                   uu___1850
                                                                   x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                   x_3bcca05110ed65b11fd8f63d3f24ed27_5)))))
                                                              ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                              (and
                                                               ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(318,46-318,60)
                                                               (or
                                                                label_8
                                                                ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(318,46-318,60)
                                                                (not
                                                                 (=
                                                                  (FStar.Seq.Base.length
                                                                   uu___1850
                                                                   x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                   (FStar.Seq.Base.append
                                                                    uu___1850
                                                                    x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                    x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                    x_3bcca05110ed65b11fd8f63d3f24ed27_5))
                                                                  (BoxInt 0))))
                                                               ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                               (forall ((@x17 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType
                                                                    @x17
                                                                    (Tm_refine_a7049906f7c1df021c0b5906f702b01a
                                                                     uu___1850))
                                                                   ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                                   (=
                                                                    @x17
                                                                    (FStar.Seq.Base.append
                                                                     uu___1850
                                                                     x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                     x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                     x_3bcca05110ed65b11fd8f63d3f24ed27_5)))
                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                                  (forall ((@x18 Term))
                                                                   (! (implies
                                                                     (and
                                                                      (HasType
                                                                       @x18
                                                                       (Tm_refine_dc4be41adf6d90b594e17d3585cf114b
                                                                        uu___1850))
                                                                      ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(318,33-318,61)
                                                                      (=
                                                                       (FStar.Seq.Properties.un_snoc
                                                                        uu___1850
                                                                        x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                        (FStar.Seq.Base.append
                                                                         uu___1850
                                                                         x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                         x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                         x_3bcca05110ed65b11fd8f63d3f24ed27_5))
                                                                       @x18))
                                                                     ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                                     (forall ((@x19 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType
                                                                          @x19
                                                                          (Tm_refine_dc4be41adf6d90b594e17d3585cf114b
                                                                           uu___1850))
                                                                         ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                                         (=
                                                                          @x19
                                                                          (FStar.Seq.Properties.un_snoc
                                                                           uu___1850
                                                                           x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                           (FStar.Seq.Base.append
                                                                            uu___1850
                                                                            x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                            x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                            x_3bcca05110ed65b11fd8f63d3f24ed27_5)))
                                                                         ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                                         (=
                                                                          (FStar.Seq.Properties.un_snoc
                                                                           uu___1850
                                                                           x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                           (FStar.Seq.Base.append
                                                                            uu___1850
                                                                            x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                            x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                            x_3bcca05110ed65b11fd8f63d3f24ed27_5))
                                                                          @x19))
                                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                                        (forall ((@x20 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType
                                                                             @x20
                                                                             (FStar.Seq.Base.seq
                                                                              uu___1850
                                                                              x_5bca4130c6edf04850a4f9c0885fe535_1))
                                                                            ;; def=FStar.Seq.Base.fsti(166,21-166,23); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                                            (=
                                                                             (FStar.Pervasives.Native.fst
                                                                              uu___1850
                                                                              uu___1850
                                                                              (FStar.Seq.Base.seq
                                                                               uu___1850
                                                                               x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                                              x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                              (FStar.Seq.Properties.un_snoc
                                                                               uu___1850
                                                                               x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                               (FStar.Seq.Base.append
                                                                                uu___1850
                                                                                x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                                x_3bcca05110ed65b11fd8f63d3f24ed27_5)))
                                                                             @x20))
                                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                                           (forall ((@x21 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x21
                                                                                Prims.prop)
                                                                               ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Permutation.fst(317,10-318,79)
                                                                               (=
                                                                                (FStar.Seq.Base.equal
                                                                                 uu___1850
                                                                                 x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                 (FStar.Pervasives.Native.fst
                                                                                  uu___1850
                                                                                  uu___1850
                                                                                  (FStar.Seq.Base.seq
                                                                                   uu___1850
                                                                                   x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                                                  x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                  (FStar.Seq.Properties.un_snoc
                                                                                   uu___1850
                                                                                   x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                   (FStar.Seq.Base.append
                                                                                    uu___1850
                                                                                    x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                    x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                                    x_3bcca05110ed65b11fd8f63d3f24ed27_5)))
                                                                                 (FStar.Seq.Base.append
                                                                                  uu___1850
                                                                                  x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                  x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                                  @x7))
                                                                                @x21))
                                                                              ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Permutation.fst(318,10-318,16)
                                                                              (and
                                                                               ;; def=FStar.Seq.Permutation.fst(318,17-318,79); use=FStar.Seq.Permutation.fst(318,10-318,16)
                                                                               (or
                                                                                label_9
                                                                                ;; def=FStar.Seq.Permutation.fst(318,17-318,79); use=FStar.Seq.Permutation.fst(318,10-318,16)
                                                                                (Valid
                                                                                 ;; def=FStar.Seq.Permutation.fst(318,17-318,79); use=FStar.Seq.Permutation.fst(318,10-318,16)
                                                                                 (FStar.Seq.Base.equal
                                                                                  uu___1850
                                                                                  x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                  (FStar.Pervasives.Native.fst
                                                                                   uu___1850
                                                                                   uu___1850
                                                                                   (FStar.Seq.Base.seq
                                                                                    uu___1850
                                                                                    x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                                                   x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                   (FStar.Seq.Properties.un_snoc
                                                                                    uu___1850
                                                                                    x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                    (FStar.Seq.Base.append
                                                                                     uu___1850
                                                                                     x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                     x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                                     x_3bcca05110ed65b11fd8f63d3f24ed27_5)))
                                                                                  (FStar.Seq.Base.append
                                                                                   uu___1850
                                                                                   x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                   x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                                   @x7))))
                                                                               ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(318,10-318,16)
                                                                               (forall ((@x22 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x22
                                                                                    Prims.unit)
                                                                                   ;; def=FStar.Seq.Permutation.fst(318,17-318,79); use=FStar.Seq.Permutation.fst(318,10-318,16)
                                                                                   (Valid
                                                                                    ;; def=FStar.Seq.Permutation.fst(318,17-318,79); use=FStar.Seq.Permutation.fst(318,10-318,16)
                                                                                    (FStar.Seq.Base.equal
                                                                                     uu___1850
                                                                                     x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                     (FStar.Pervasives.Native.fst
                                                                                      uu___1850
                                                                                      uu___1850
                                                                                      (FStar.Seq.Base.seq
                                                                                       uu___1850
                                                                                       x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                                                      x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                      (FStar.Seq.Properties.un_snoc
                                                                                       uu___1850
                                                                                       x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                       (FStar.Seq.Base.append
                                                                                        uu___1850
                                                                                        x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                        x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                                        x_3bcca05110ed65b11fd8f63d3f24ed27_5)))
                                                                                     (FStar.Seq.Base.append
                                                                                      uu___1850
                                                                                      x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                      x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                                      @x7))))
                                                                                  ;; def=FStar.Seq.Permutation.fst(316,8-316,15); use=FStar.Seq.Permutation.fst(318,10-318,79)
                                                                                  (or
                                                                                   label_10
                                                                                   ;; def=FStar.Seq.Permutation.fst(316,8-316,15); use=FStar.Seq.Permutation.fst(318,10-318,79)
                                                                                   (Valid
                                                                                    ;; def=FStar.Seq.Permutation.fst(316,8-316,15); use=FStar.Seq.Permutation.fst(318,10-318,79)
                                                                                    (ApplyTT
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                         uu___1850)
                                                                                        x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                                                       x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                                                      (FStar.Seq.Permutation.foldm_snoc
                                                                                       uu___1850
                                                                                       x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                       x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                                                       x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                                                       (FStar.Seq.Properties.snoc
                                                                                        uu___1850
                                                                                        x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                        (FStar.Seq.Base.append
                                                                                         uu___1850
                                                                                         x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                         x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                                         @x7)
                                                                                        @x8)))
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        (ApplyTT
                                                                                         (ApplyTT
                                                                                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                                                           uu___1850)
                                                                                          x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                                                         x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                                                        x_0d9ab9830835880191407bb5cc1b5eb2_3)
                                                                                       @x8)
                                                                                      (FStar.Seq.Permutation.foldm_snoc
                                                                                       uu___1850
                                                                                       x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                       x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                                                       x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                                                       (FStar.Seq.Base.append
                                                                                        uu___1850
                                                                                        x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                                        x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                                        @x7)))))))
                                                                                 :qid @query.34))))
                                                                             :qid @query.33)))
                                                                          :qid @query.32)))
                                                                       :qid @query.31)))
                                                                    :qid @query.30)))
                                                                 :qid @query.29))))
                                                             :qid @query.28)))
                                                          :qid @query.27))))
                                                      :qid @query.26)))
                                                   :qid @query.25))))
                                               :qid @query.21))
                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                             (forall ((@x12 Term))
                                              (! (implies
                                                (HasType
                                                 @x12
                                                 (Tm_arrow_a3602c6eac18dbcffe94c6ecbde771a0
                                                  uu___1850
                                                  @x8
                                                  @x7))
                                                ;; def=FStar.Seq.Permutation.fst(310,6-330,7); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                                (forall ((@x13 Term))
                                                 (! (implies
                                                   (HasType @x13 Prims.unit)
                                                   ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(322,18-324,81)
                                                   (and
                                                    ;; def=FStar.Seq.Permutation.fst(304,4-330,8); use=FStar.Seq.Permutation.fst(322,41-322,44)
                                                    (or
                                                     label_11
                                                     ;; def=FStar.Seq.Permutation.fst(304,4-330,8); use=FStar.Seq.Permutation.fst(322,41-322,44)
                                                     (Valid
                                                      ;; def=FStar.Seq.Permutation.fst(304,4-330,8); use=FStar.Seq.Permutation.fst(322,41-322,44)
                                                      (Prims.precedes
                                                       U_zero
                                                       U_zero
                                                       Prims.nat
                                                       Prims.nat
                                                       (FStar.Seq.Base.length
                                                        uu___1850
                                                        x_5bca4130c6edf04850a4f9c0885fe535_1
                                                        @x7)
                                                       (FStar.Seq.Base.length
                                                        uu___1850
                                                        x_5bca4130c6edf04850a4f9c0885fe535_1
                                                        x_3bcca05110ed65b11fd8f63d3f24ed27_5))))
                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(322,18-324,81)
                                                    (forall ((@x14 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType
                                                         @x14
                                                         (FStar.Seq.Base.seq
                                                          uu___1850
                                                          x_5bca4130c6edf04850a4f9c0885fe535_1))
                                                        ;; def=FStar.Seq.Permutation.fsti(86,68-86,70); use=FStar.Seq.Permutation.fst(322,18-324,81)
                                                        (= @x7 @x14))
                                                       ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(322,18-322,35)
                                                       (forall ((@x15 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x15 Prims.unit)
                                                           ;; def=FStar.Seq.Permutation.fsti(88,13-89,63); use=FStar.Seq.Permutation.fst(322,18-322,35)
                                                           (Valid
                                                            ;; def=FStar.Seq.Permutation.fsti(88,13-89,63); use=FStar.Seq.Permutation.fst(322,18-322,35)
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                 uu___1850)
                                                                x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                               x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                              (FStar.Seq.Permutation.foldm_snoc
                                                               uu___1850
                                                               x_5bca4130c6edf04850a4f9c0885fe535_1
                                                               x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                               x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                               (FStar.Seq.Base.append
                                                                uu___1850
                                                                x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                @x7)))
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                                   uu___1850)
                                                                  x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                                 x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                                x_0d9ab9830835880191407bb5cc1b5eb2_3)
                                                               (FStar.Seq.Permutation.foldm_snoc
                                                                uu___1850
                                                                x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                                x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                                x_3bcca05110ed65b11fd8f63d3f24ed27_4))
                                                              (FStar.Seq.Permutation.foldm_snoc
                                                               uu___1850
                                                               x_5bca4130c6edf04850a4f9c0885fe535_1
                                                               x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                               x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                               @x7)))))
                                                          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,60-57,96); use=FStar.Seq.Permutation.fst(323,20-323,30)
                                                          (and
                                                           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(323,20-323,30)
                                                           (or
                                                            label_12
                                                            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(323,20-323,30)
                                                            (Valid
                                                             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(323,20-323,30)
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                  uu___1850)
                                                                 x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                                x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                               @x8)
                                                              @x8)))
                                                           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(323,20-323,30)
                                                           (or
                                                            label_13
                                                            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(323,20-323,30)
                                                            (Valid
                                                             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(323,20-323,30)
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                  uu___1850)
                                                                 x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                                x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                               (FStar.Seq.Permutation.foldm_snoc
                                                                uu___1850
                                                                x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                                x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                                (FStar.Seq.Base.append
                                                                 uu___1850
                                                                 x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                 x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                                                 @x7)))
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                                    uu___1850)
                                                                   x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                                  x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                                 x_0d9ab9830835880191407bb5cc1b5eb2_3)
                                                                (FStar.Seq.Permutation.foldm_snoc
                                                                 uu___1850
                                                                 x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                 x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                                 x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                                 x_3bcca05110ed65b11fd8f63d3f24ed27_4))
                                                               (FStar.Seq.Permutation.foldm_snoc
                                                                uu___1850
                                                                x_5bca4130c6edf04850a4f9c0885fe535_1
                                                                x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                                x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                                @x7)))))))
                                                         :qid @query.38)))
                                                      :qid @query.37))))
                                                  :qid @query.36)))
                                               :qid @query.35))))
                                           :qid @query.20)))
                                        :qid @query.19))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                      (forall ((@x10 Term))
                                       (! (implies
                                         (HasType
                                          @x10
                                          (Tm_arrow_2bcc3f37947f711ed97e8ad80f0f7ed6
                                           uu___1850
                                           @x8
                                           @x7))
                                         ;; def=FStar.Seq.Permutation.fst(310,6-330,7); use=FStar.Seq.Permutation.fst(310,6-330,7)
                                         (forall ((@x11 Term))
                                          (! (implies
                                            (HasType @x11 Prims.unit)
                                            ;; def=FStar.Seq.Permutation.fst(328,8-328,15); use=FStar.Seq.Permutation.fst(328,16-328,19)
                                            (or
                                             label_14
                                             ;; def=FStar.Seq.Permutation.fst(328,8-328,15); use=FStar.Seq.Permutation.fst(328,16-328,19)
                                             (Valid
                                              ;; def=FStar.Seq.Permutation.fst(328,8-328,15); use=FStar.Seq.Permutation.fst(328,16-328,19)
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                   uu___1850)
                                                  x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                 x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                      uu___1850)
                                                     x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                    x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                   x_0d9ab9830835880191407bb5cc1b5eb2_3)
                                                  (FStar.Seq.Permutation.foldm_snoc
                                                   uu___1850
                                                   x_5bca4130c6edf04850a4f9c0885fe535_1
                                                   x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                   x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                   x_3bcca05110ed65b11fd8f63d3f24ed27_4))
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                       uu___1850)
                                                      x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                     x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                    x_0d9ab9830835880191407bb5cc1b5eb2_3)
                                                   @x8)
                                                  (FStar.Seq.Permutation.foldm_snoc
                                                   uu___1850
                                                   x_5bca4130c6edf04850a4f9c0885fe535_1
                                                   x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                   x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                   @x7))))
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                     uu___1850)
                                                    x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                   x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                  x_0d9ab9830835880191407bb5cc1b5eb2_3)
                                                 (FStar.Seq.Permutation.foldm_snoc
                                                  uu___1850
                                                  x_5bca4130c6edf04850a4f9c0885fe535_1
                                                  x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                  x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                  x_3bcca05110ed65b11fd8f63d3f24ed27_4))
                                                (FStar.Seq.Permutation.foldm_snoc
                                                 uu___1850
                                                 x_5bca4130c6edf04850a4f9c0885fe535_1
                                                 x_d431fd1c972d1e107ea9d86dc99fa389_2
                                                 x_0d9ab9830835880191407bb5cc1b5eb2_3
                                                 x_3bcca05110ed65b11fd8f63d3f24ed27_5))))))
                                           :qid @query.40)))
                                        :qid @query.39))))
                                    :qid @query.18))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                  (forall ((@x9 Term))
                                   (! (implies
                                     (HasType
                                      @x9
                                      (Tm_arrow_a77d26abc47b01f56b94b352429602c7 uu___1850))
                                     ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                     (and
                                      ;; def=FStar.Calc.fsti(43,4-43,55); use=FStar.Calc.fsti(43,4-43,55)
                                      (forall ((@x10 Term) (@x11 Term))
                                       (! (implies
                                         (and
                                          (HasType @x10 x_5bca4130c6edf04850a4f9c0885fe535_1)
                                          (HasType @x11 x_5bca4130c6edf04850a4f9c0885fe535_1)
                                          ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                                          (exists ((@x12 Term))
                                           (! (and
                                             (HasType @x12 x_5bca4130c6edf04850a4f9c0885fe535_1)
                                             ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                                             (exists ((@x13 Term))
                                              (! (and
                                                (HasType @x13 x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                                                (exists ((@x14 Term))
                                                 (! (and
                                                   (HasType
                                                    @x14
                                                    x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                   ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                                                   (exists ((@x15 Term))
                                                    (! (and
                                                      (HasType
                                                       @x15
                                                       x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                      ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                                                      (exists ((@x16 Term))
                                                       (! (and
                                                         (HasType
                                                          @x16
                                                          x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                         ;; def=FStar.Calc.fsti(36,12-36,18); use=FStar.Calc.fsti(36,12-36,18)
                                                         (= @x10 @x16)
                                                         ;; def=FStar.Seq.Permutation.fst(313,8-313,15); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                                         (Valid
                                                          ;; def=FStar.Seq.Permutation.fst(313,8-313,15); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                               uu___1850)
                                                              x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                             x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                            @x16)
                                                           @x15)))
                                                        :qid @query.47))
                                                      ;; def=FStar.Seq.Permutation.fst(316,8-316,15); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                                      (Valid
                                                       ;; def=FStar.Seq.Permutation.fst(316,8-316,15); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                            uu___1850)
                                                           x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                          x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                         @x15)
                                                        @x14)))
                                                     :qid @query.46))
                                                   ;; def=FStar.Seq.Permutation.fst(322,8-322,15); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                                   (Valid
                                                    ;; def=FStar.Seq.Permutation.fst(322,8-322,15); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                         uu___1850)
                                                        x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                       x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                      @x14)
                                                     @x13)))
                                                  :qid @query.45))
                                                ;; def=FStar.Seq.Permutation.fst(326,8-326,15); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                                (Valid
                                                 ;; def=FStar.Seq.Permutation.fst(326,8-326,15); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                      uu___1850)
                                                     x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                    x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                   @x13)
                                                  @x12)))
                                               :qid @query.44))
                                             ;; def=FStar.Seq.Permutation.fst(328,8-328,15); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                             (Valid
                                              ;; def=FStar.Seq.Permutation.fst(328,8-328,15); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                   uu___1850)
                                                  x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                 x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                                @x12)
                                               @x11)))
                                            :qid @query.43)))
                                         ;; def=FStar.Seq.Permutation.fst(310,11-310,18); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                         (or
                                          label_15
                                          ;; def=FStar.Seq.Permutation.fst(310,11-310,18); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                          (Valid
                                           ;; def=FStar.Seq.Permutation.fst(310,11-310,18); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                uu___1850)
                                               x_5bca4130c6edf04850a4f9c0885fe535_1)
                                              x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                             @x10)
                                            @x11))))
                                        :qid @query.42))
                                      ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                      (forall ((@x10 Term))
                                       (! (implies
                                         (and
                                          (HasType @x10 Prims.unit)
                                          ;; def=FStar.Seq.Permutation.fst(310,11-310,18); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                          (Valid
                                           ;; def=FStar.Seq.Permutation.fst(310,11-310,18); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                uu___1850)
                                               x_5bca4130c6edf04850a4f9c0885fe535_1)
                                              x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                             (FStar.Seq.Permutation.foldm_snoc
                                              uu___1850
                                              x_5bca4130c6edf04850a4f9c0885fe535_1
                                              x_d431fd1c972d1e107ea9d86dc99fa389_2
                                              x_0d9ab9830835880191407bb5cc1b5eb2_3
                                              (FStar.Seq.Base.append
                                               uu___1850
                                               x_5bca4130c6edf04850a4f9c0885fe535_1
                                               x_3bcca05110ed65b11fd8f63d3f24ed27_4
                                               x_3bcca05110ed65b11fd8f63d3f24ed27_5)))
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                  uu___1850)
                                                 x_5bca4130c6edf04850a4f9c0885fe535_1)
                                                x_d431fd1c972d1e107ea9d86dc99fa389_2)
                                               x_0d9ab9830835880191407bb5cc1b5eb2_3)
                                              (FStar.Seq.Permutation.foldm_snoc
                                               uu___1850
                                               x_5bca4130c6edf04850a4f9c0885fe535_1
                                               x_d431fd1c972d1e107ea9d86dc99fa389_2
                                               x_0d9ab9830835880191407bb5cc1b5eb2_3
                                               x_3bcca05110ed65b11fd8f63d3f24ed27_4))
                                             (FStar.Seq.Permutation.foldm_snoc
                                              uu___1850
                                              x_5bca4130c6edf04850a4f9c0885fe535_1
                                              x_d431fd1c972d1e107ea9d86dc99fa389_2
                                              x_0d9ab9830835880191407bb5cc1b5eb2_3
                                              x_3bcca05110ed65b11fd8f63d3f24ed27_5)))))
                                         ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                         (Valid
                                          ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(304,4-330,8)
                                          (ApplyTT @x3 @x10)))
                                        :qid @query.48))))
                                    :qid @query.41))))
                                :qid @query.17)))
                             :qid @query.16)))
                          :qid @query.15)))
                       :qid @query.14))))
                   :qid @query.13)))))
              :qid @query.10)))
           :qid @query.6)))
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

; QUERY ID: (FStar.Seq.Permutation.foldm_snoc_append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___83 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_fbedaf096a410bd25764b26c0755ccd2))
  :named @kick_partial_app_fbedaf096a410bd25764b26c0755ccd2))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_6f8e297382c3a907abaf79e4a7da53db))
  :named @kick_partial_app_6f8e297382c3a907abaf79e4a7da53db))



























; Encoding query formula : forall (a: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv a)
;   (m: FStar.Algebra.CommMonoid.Equiv.cm a eq)
;   (s1: FStar.Seq.Base.seq a)
;   (s2: FStar.Seq.Base.seq a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         eq.eq (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.append s1 s2))
;           (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.append s2 s1)) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: a). {:pattern eq.eq x x} eq.eq x x) /\
;         (forall (x: a) (y: a). {:pattern eq.eq x y} eq.eq x y ==> eq.eq y x) /\
;         (forall (x: a) (y: a) (z: a). {:pattern eq.eq x y; eq.eq y z}
;             eq.eq x y /\ eq.eq y z ==> eq.eq x z) ==>
;         (forall (pure_result: Prims.unit).
;             (forall (x: a) (y: a). {:pattern m.mult x y} eq.eq (m.mult x y) (m.mult y x)) /\
;             (forall (x: a) (y: a) (z: a). {:pattern m.mult x (m.mult y z)}
;                 eq.eq (m.mult x (m.mult y z)) (m.mult (m.mult x y) z)) /\
;             (forall (x: a). {:pattern m.mult x m.unit} eq.eq (m.mult x m.unit) x) ==>
;             (forall (pure_result: Prims.unit).
;                 eq.eq (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.append s1 s2))
;                   (m.mult (FStar.Seq.Permutation.foldm_snoc m s1)
;                       (FStar.Seq.Permutation.foldm_snoc m s2)) ==>
;                 (forall (pure_result: Prims.unit).
;                     eq.eq (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.append s2 s1))
;                       (m.mult (FStar.Seq.Permutation.foldm_snoc m s2)
;                           (FStar.Seq.Permutation.foldm_snoc m s1)) ==>
;                     p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let foldm_snoc_sym’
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
       (HasType @x0 (Tm_type uu___83))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___83 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___83 @x0 @x1))
       (HasType @x3 (FStar.Seq.Base.seq uu___83 @x0))
       (HasType @x4 (FStar.Seq.Base.seq uu___83 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(336,4-339,29)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Seq.Permutation.fst(335,13-335,78); use=FStar.Seq.Permutation.fst(336,4-339,29)
              (or
               label_2
               ;; def=FStar.Seq.Permutation.fst(335,13-335,78); use=FStar.Seq.Permutation.fst(336,4-339,29)
               (Valid
                ;; def=FStar.Seq.Permutation.fst(335,13-335,78); use=FStar.Seq.Permutation.fst(336,4-339,29)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83) @x0)
                   @x1)
                  (FStar.Seq.Permutation.foldm_snoc
                   uu___83
                   @x0
                   @x1
                   @x2
                   (FStar.Seq.Base.append uu___83 @x0 @x3 @x4)))
                 (FStar.Seq.Permutation.foldm_snoc
                  uu___83
                  @x0
                  @x1
                  @x2
                  (FStar.Seq.Base.append uu___83 @x0 @x4 @x3))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(336,4-339,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(336,4-339,29)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(336,4-339,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(336,4-339,29)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(336,7-336,19)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,10-30,57); use=FStar.Seq.Permutation.fst(336,7-336,19)
             (forall ((@x7 Term))
              (! (implies
                (HasType @x7 @x0)
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,45-30,56); use=FStar.Seq.Permutation.fst(336,7-336,19)
                (Valid
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,45-30,56); use=FStar.Seq.Permutation.fst(336,7-336,19)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83) @x0)
                    @x1)
                   @x7)
                  @x7)))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83) @x0)
                    @x1)
                   @x7)
                  @x7))
               :qid @query.4))
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,10-31,75); use=FStar.Seq.Permutation.fst(336,7-336,19)
             (forall ((@x7 Term) (@x8 Term))
              (! (implies
                (and
                 (HasType @x7 @x0)
                 (HasType @x8 @x0)
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,47-31,58); use=FStar.Seq.Permutation.fst(336,7-336,19)
                 (Valid
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,47-31,58); use=FStar.Seq.Permutation.fst(336,7-336,19)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83) @x0)
                     @x1)
                    @x7)
                   @x8)))
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,63-31,74); use=FStar.Seq.Permutation.fst(336,7-336,19)
                (Valid
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,63-31,74); use=FStar.Seq.Permutation.fst(336,7-336,19)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83) @x0)
                    @x1)
                   @x8)
                  @x7)))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83) @x0)
                    @x1)
                   @x7)
                  @x8))
               :qid @query.5))
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,10-32,101); use=FStar.Seq.Permutation.fst(336,7-336,19)
             (forall ((@x7 Term) (@x8 Term) (@x9 Term))
              (! (implies
                (and
                 (HasType @x7 @x0)
                 (HasType @x8 @x0)
                 (HasType @x9 @x0)
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,57-32,68); use=FStar.Seq.Permutation.fst(336,7-336,19)
                 (Valid
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,57-32,68); use=FStar.Seq.Permutation.fst(336,7-336,19)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83) @x0)
                     @x1)
                    @x7)
                   @x8))
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,72-32,83); use=FStar.Seq.Permutation.fst(336,7-336,19)
                 (Valid
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,72-32,83); use=FStar.Seq.Permutation.fst(336,7-336,19)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83) @x0)
                     @x1)
                    @x8)
                   @x9)))
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,89-32,100); use=FStar.Seq.Permutation.fst(336,7-336,19)
                (Valid
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,89-32,100); use=FStar.Seq.Permutation.fst(336,7-336,19)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83) @x0)
                    @x1)
                   @x7)
                  @x9)))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83) @x0)
                    @x1)
                   @x7)
                  @x8)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83) @x0)
                    @x1)
                   @x8)
                  @x9))
               :qid @query.6)))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(337,4-337,20)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Prims.unit)
                ;; def=FStar.Seq.Permutation.fst(246,10-246,78); use=FStar.Seq.Permutation.fst(337,4-337,20)
                (forall ((@x8 Term) (@x9 Term))
                 (! (implies
                   (and (HasType @x8 @x0) (HasType @x9 @x0))
                   ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(337,4-337,20)
                   (Valid
                    ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(337,4-337,20)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83)
                        @x0)
                       @x1)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___83)
                           @x0)
                          @x1)
                         @x2)
                        @x8)
                       @x9))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___83)
                          @x0)
                         @x1)
                        @x2)
                       @x9)
                      @x8))))
                  :pattern
                   ((ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___83)
                         @x0)
                        @x1)
                       @x2)
                      @x8)
                     @x9))
                  :qid @query.8))
                ;; def=FStar.Seq.Permutation.fst(247,10-247,113); use=FStar.Seq.Permutation.fst(337,4-337,20)
                (forall ((@x8 Term) (@x9 Term) (@x10 Term))
                 (! (implies
                   (and (HasType @x8 @x0) (HasType @x9 @x0) (HasType @x10 @x0))
                   ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(337,4-337,20)
                   (Valid
                    ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(337,4-337,20)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83)
                        @x0)
                       @x1)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___83)
                           @x0)
                          @x1)
                         @x2)
                        @x8)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___83)
                            @x0)
                           @x1)
                          @x2)
                         @x9)
                        @x10)))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___83)
                          @x0)
                         @x1)
                        @x2)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___83)
                            @x0)
                           @x1)
                          @x2)
                         @x8)
                        @x9))
                      @x10))))
                  :pattern
                   ((ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___83)
                         @x0)
                        @x1)
                       @x2)
                      @x8)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___83)
                          @x0)
                         @x1)
                        @x2)
                       @x9)
                      @x10)))
                  :qid @query.9))
                ;; def=FStar.Seq.Permutation.fst(248,10-248,75); use=FStar.Seq.Permutation.fst(337,4-337,20)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType @x8 @x0)
                   ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(337,4-337,20)
                   (Valid
                    ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(337,4-337,20)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83)
                        @x0)
                       @x1)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___83)
                           @x0)
                          @x1)
                         @x2)
                        @x8)
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit uu___83 @x0 @x1 @x2)))
                     @x8)))
                  :pattern
                   ((ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___83)
                         @x0)
                        @x1)
                       @x2)
                      @x8)
                     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit uu___83 @x0 @x1 @x2)))
                  :qid @query.10)))
               ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(338,4-338,21)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 Prims.unit)
                   ;; def=FStar.Seq.Permutation.fsti(88,13-89,63); use=FStar.Seq.Permutation.fst(338,4-338,21)
                   (Valid
                    ;; def=FStar.Seq.Permutation.fsti(88,13-89,63); use=FStar.Seq.Permutation.fst(338,4-338,21)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83)
                        @x0)
                       @x1)
                      (FStar.Seq.Permutation.foldm_snoc
                       uu___83
                       @x0
                       @x1
                       @x2
                       (FStar.Seq.Base.append uu___83 @x0 @x3 @x4)))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___83)
                          @x0)
                         @x1)
                        @x2)
                       (FStar.Seq.Permutation.foldm_snoc uu___83 @x0 @x1 @x2 @x3))
                      (FStar.Seq.Permutation.foldm_snoc uu___83 @x0 @x1 @x2 @x4)))))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(339,4-339,21)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 Prims.unit)
                      ;; def=FStar.Seq.Permutation.fsti(88,13-89,63); use=FStar.Seq.Permutation.fst(339,4-339,21)
                      (Valid
                       ;; def=FStar.Seq.Permutation.fsti(88,13-89,63); use=FStar.Seq.Permutation.fst(339,4-339,21)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___83)
                           @x0)
                          @x1)
                         (FStar.Seq.Permutation.foldm_snoc
                          uu___83
                          @x0
                          @x1
                          @x2
                          (FStar.Seq.Base.append uu___83 @x0 @x4 @x3)))
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___83)
                             @x0)
                            @x1)
                           @x2)
                          (FStar.Seq.Permutation.foldm_snoc uu___83 @x0 @x1 @x2 @x4))
                         (FStar.Seq.Permutation.foldm_snoc uu___83 @x0 @x1 @x2 @x3)))))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(339,4-339,21)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(339,4-339,21)
                      (ApplyTT @x5 @x9)))
                    :qid @query.12)))
                 :qid @query.11)))
              :qid @query.7)))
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

; QUERY ID: (FStar.Seq.Permutation.foldm_snoc_sym, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.cons (Universe Term Term Term) Term)
(declare-fun Tm_refine_5542e74c2098708b2a57cce4179a9c2e (Universe Term Term Term) Term)
(declare-fun Tm_refine_ddd44b85040d1947cca83550b7e21966 (Term) Term)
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
; haseq for Tm_refine_5542e74c2098708b2a57cce4179a9c2e
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named haseqTm_refine_5542e74c2098708b2a57cce4179a9c2e))
; haseq for Tm_refine_ddd44b85040d1947cca83550b7e21966
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0))))
    :qid haseqTm_refine_ddd44b85040d1947cca83550b7e21966))
  :named haseqTm_refine_ddd44b85040d1947cca83550b7e21966))
; Lemma: FStar.Seq.Properties.cons_index_slice
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x3)))
     ;; def=FStar.Seq.Properties.fsti(599,11-599,58); use=FStar.Seq.Properties.fsti(599,11-599,58)
     (=
      (FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Base.index @u0 @x1 @x2 @x3)
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x5 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :pattern
     ((FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Base.index @u0 @x1 @x2 @x3)
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x5 @x4)))
    :qid lemma_FStar.Seq.Properties.cons_index_slice))
  :named lemma_FStar.Seq.Properties.cons_index_slice))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(595,11-595,16); use=FStar.Seq.Properties.fsti(595,11-595,16)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(595,20-595,33); use=FStar.Seq.Properties.fsti(595,20-595,33)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named refinement_interpretation_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(596,9-596,17); use=FStar.Seq.Properties.fsti(596,9-596,17)
      (= @x1 (Prims.op_Addition @x2 (BoxInt 1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x2)))
    :qid refinement_interpretation_Tm_refine_ddd44b85040d1947cca83550b7e21966))
  :named refinement_interpretation_Tm_refine_ddd44b85040d1947cca83550b7e21966))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named refinement_kinding_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ddd44b85040d1947cca83550b7e21966))
  :named refinement_kinding_Tm_refine_ddd44b85040d1947cca83550b7e21966))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___1807 () Universe)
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
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_6cfbc7ee03913bcc711e1dd1cfd01415))
  :named @kick_partial_app_6cfbc7ee03913bcc711e1dd1cfd01415))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_8f9eff91f337dd375da1061a0720a3a1))
  :named @kick_partial_app_8f9eff91f337dd375da1061a0720a3a1))





(declare-fun Tm_abs_349183aba1dc5a874c515a03c69dbc89 (Term Universe Term) Term)
; typing_Tm_abs_349183aba1dc5a874c515a03c69dbc89
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(352,6-352,13); use=FStar.Seq.Permutation.fst(347,4-376,5)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x0 @u1 @x2)
     (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1))
    :pattern ((Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x0 @u1 @x2))
    :qid typing_Tm_abs_349183aba1dc5a874c515a03c69dbc89))
  :named typing_Tm_abs_349183aba1dc5a874c515a03c69dbc89))
; interpretation_Tm_abs_349183aba1dc5a874c515a03c69dbc89
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(352,6-352,13); use=FStar.Seq.Permutation.fst(347,4-376,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u3 @x4) @x0) @x1)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u3) @x2) @x4)
       @x0)
      @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_349183aba1dc5a874c515a03c69dbc89))
  :named interpretation_Tm_abs_349183aba1dc5a874c515a03c69dbc89))





; _: unit   -> squash (calc_pack [             (fun x13 y14 -> eq.eq x13 y14 <: prop);             fun x11 y12 -> eq.eq x11 y12 <: prop           ]           (foldm_snoc m (append s1 (cons x s2)))           (m.mult (foldm_snoc m s1) (m.mult (foldm_snoc m (create 1 x)) (foldm_snoc m s2))))
(declare-fun Tm_arrow_b65392dce07c00be7e7130839b8fd271 (Universe Term Term Term Term Term Term) Term)
; kinding_Tm_arrow_b65392dce07c00be7e7130839b8fd271
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(347,4-376,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_arrow_b65392dce07c00be7e7130839b8fd271 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_arrow_b65392dce07c00be7e7130839b8fd271 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid kinding_Tm_arrow_b65392dce07c00be7e7130839b8fd271))
  :named kinding_Tm_arrow_b65392dce07c00be7e7130839b8fd271))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(347,4-376,5)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b65392dce07c00be7e7130839b8fd271 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b65392dce07c00be7e7130839b8fd271 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid FStar.Seq.Permutation_pre_typing_Tm_arrow_b65392dce07c00be7e7130839b8fd271))
  :named FStar.Seq.Permutation_pre_typing_Tm_arrow_b65392dce07c00be7e7130839b8fd271))
; interpretation_Tm_arrow_b65392dce07c00be7e7130839b8fd271
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(347,4-376,5)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b65392dce07c00be7e7130839b8fd271 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(347,4-376,5)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 Prims.unit)
         (HasType
          (ApplyTT @x0 @x8)
          (Prims.squash
           (FStar.Calc.calc_pack
            @u1
            @x2
            (Prims.Cons
             @u1
             (FStar.Preorder.relation @u1 @x2)
             (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
             (Prims.Cons
              @u1
              (FStar.Preorder.relation @u1 @x2)
              (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
              (Prims.Nil @u1 (FStar.Preorder.relation @u1 @x2))))
            (FStar.Seq.Permutation.foldm_snoc
             @u1
             @x2
             @x3
             @x4
             (FStar.Seq.Base.append @u1 @x2 @x5 (FStar.Seq.Base.cons @u1 @x2 @x6 @x7)))
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1) @x2)
                @x3)
               @x4)
              (FStar.Seq.Permutation.foldm_snoc @u1 @x2 @x3 @x4 @x5))
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1) @x2)
                 @x3)
                @x4)
               (FStar.Seq.Permutation.foldm_snoc
                @u1
                @x2
                @x3
                @x4
                (FStar.Seq.Base.create @u1 @x2 (BoxInt 1) @x6)))
              (FStar.Seq.Permutation.foldm_snoc @u1 @x2 @x3 @x4 @x7)))))))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_b65392dce07c00be7e7130839b8fd271.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_b65392dce07c00be7e7130839b8fd271 @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_b65392dce07c00be7e7130839b8fd271))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_b65392dce07c00be7e7130839b8fd271))
























; _: unit   -> squash (calc_pack [             (fun x17 y18 -> eq.eq x17 y18 <: prop);             (fun x15 y16 -> eq.eq x15 y16 <: prop);             (fun x13 y14 -> eq.eq x13 y14 <: prop);             fun x11 y12 -> eq.eq x11 y12 <: prop           ]           (foldm_snoc m (append s1 (cons x s2)))           (m.mult x (m.mult (foldm_snoc m s1) (foldm_snoc m s2))))
(declare-fun Tm_arrow_01392d8ac78fed2406540e0b75a7124d (Universe Term Term Term Term Term Term) Term)
; kinding_Tm_arrow_01392d8ac78fed2406540e0b75a7124d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(347,4-376,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_arrow_01392d8ac78fed2406540e0b75a7124d @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_arrow_01392d8ac78fed2406540e0b75a7124d @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid kinding_Tm_arrow_01392d8ac78fed2406540e0b75a7124d))
  :named kinding_Tm_arrow_01392d8ac78fed2406540e0b75a7124d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(347,4-376,5)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_01392d8ac78fed2406540e0b75a7124d @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_01392d8ac78fed2406540e0b75a7124d @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid FStar.Seq.Permutation_pre_typing_Tm_arrow_01392d8ac78fed2406540e0b75a7124d))
  :named FStar.Seq.Permutation_pre_typing_Tm_arrow_01392d8ac78fed2406540e0b75a7124d))
; interpretation_Tm_arrow_01392d8ac78fed2406540e0b75a7124d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(347,4-376,5)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_01392d8ac78fed2406540e0b75a7124d @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Seq.Permutation.fst(347,4-376,5)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 Prims.unit)
         (HasType
          (ApplyTT @x0 @x8)
          (Prims.squash
           (FStar.Calc.calc_pack
            @u1
            @x2
            (Prims.Cons
             @u1
             (FStar.Preorder.relation @u1 @x2)
             (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
             (Prims.Cons
              @u1
              (FStar.Preorder.relation @u1 @x2)
              (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
              (Prims.Cons
               @u1
               (FStar.Preorder.relation @u1 @x2)
               (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
               (Prims.Cons
                @u1
                (FStar.Preorder.relation @u1 @x2)
                (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
                (Prims.Nil @u1 (FStar.Preorder.relation @u1 @x2))))))
            (FStar.Seq.Permutation.foldm_snoc
             @u1
             @x2
             @x3
             @x4
             (FStar.Seq.Base.append @u1 @x2 @x5 (FStar.Seq.Base.cons @u1 @x2 @x6 @x7)))
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1) @x2)
                @x3)
               @x4)
              @x6)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1) @x2)
                 @x3)
                @x4)
               (FStar.Seq.Permutation.foldm_snoc @u1 @x2 @x3 @x4 @x5))
              (FStar.Seq.Permutation.foldm_snoc @u1 @x2 @x3 @x4 @x7)))))))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_01392d8ac78fed2406540e0b75a7124d.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_01392d8ac78fed2406540e0b75a7124d @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_01392d8ac78fed2406540e0b75a7124d))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_01392d8ac78fed2406540e0b75a7124d))





















; _: unit   -> squash (calc_pack [             (fun x19 y20 -> eq.eq x19 y20 <: prop);             (fun x17 y18 -> eq.eq x17 y18 <: prop);             (fun x15 y16 -> eq.eq x15 y16 <: prop);             (fun x13 y14 -> eq.eq x13 y14 <: prop);             fun x11 y12 -> eq.eq x11 y12 <: prop           ]           (foldm_snoc m (append s1 (cons x s2)))           (m.mult x (foldm_snoc m (append s1 s2))))
(declare-fun Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8 (Universe Term Term Term Term Term Term) Term)
; kinding_Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Seq.Permutation.fst(345,4-376,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid kinding_Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8))
  :named kinding_Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Seq.Permutation.fst(345,4-376,5)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid FStar.Seq.Permutation_pre_typing_Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8))
  :named FStar.Seq.Permutation_pre_typing_Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8))
; interpretation_Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Seq.Permutation.fst(345,4-376,5)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Seq.Permutation.fst(345,4-376,5)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 Prims.unit)
         (HasType
          (ApplyTT @x0 @x8)
          (Prims.squash
           (FStar.Calc.calc_pack
            @u1
            @x2
            (Prims.Cons
             @u1
             (FStar.Preorder.relation @u1 @x2)
             (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
             (Prims.Cons
              @u1
              (FStar.Preorder.relation @u1 @x2)
              (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
              (Prims.Cons
               @u1
               (FStar.Preorder.relation @u1 @x2)
               (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
               (Prims.Cons
                @u1
                (FStar.Preorder.relation @u1 @x2)
                (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
                (Prims.Cons
                 @u1
                 (FStar.Preorder.relation @u1 @x2)
                 (Tm_abs_349183aba1dc5a874c515a03c69dbc89 @x2 @u1 @x3)
                 (Prims.Nil @u1 (FStar.Preorder.relation @u1 @x2)))))))
            (FStar.Seq.Permutation.foldm_snoc
             @u1
             @x2
             @x3
             @x4
             (FStar.Seq.Base.append @u1 @x2 @x5 (FStar.Seq.Base.cons @u1 @x2 @x6 @x7)))
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u1) @x2)
                @x3)
               @x4)
              @x6)
             (FStar.Seq.Permutation.foldm_snoc
              @u1
              @x2
              @x3
              @x4
              (FStar.Seq.Base.append @u1 @x2 @x5 @x7)))))))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8 @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8))


































; Encoding query formula : forall (a: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv a)
;   (m: FStar.Algebra.CommMonoid.Equiv.cm a eq)
;   (s1: FStar.Seq.Base.seq a)
;   (x: a)
;   (s2: FStar.Seq.Base.seq a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         eq.eq (FStar.Seq.Permutation.foldm_snoc m
;               (FStar.Seq.Base.append s1 (FStar.Seq.Base.cons x s2)))
;           (m.mult x (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.append s1 s2))) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: a). {:pattern eq.eq x x} eq.eq x x) /\
;         (forall (x: a) (y: a). {:pattern eq.eq x y} eq.eq x y ==> eq.eq y x) /\
;         (forall (x: a) (y: a) (z: a). {:pattern eq.eq x y; eq.eq y z}
;             eq.eq x y /\ eq.eq y z ==> eq.eq x z) ==>
;         (forall (pure_result: Prims.unit).
;             (forall (x: a) (y: a). {:pattern m.mult x y} eq.eq (m.mult x y) (m.mult y x)) /\
;             (forall (x: a) (y: a) (z: a). {:pattern m.mult x (m.mult y z)}
;                 eq.eq (m.mult x (m.mult y z)) (m.mult (m.mult x y) z)) /\
;             (forall (x: a). {:pattern m.mult x m.unit} eq.eq (m.mult x m.unit) x) ==>
;             (forall (_: Prims.unit).
;                 (* - Could not prove post-condition *)
;                 (forall (_: Prims.unit).
;                     (* - Could not prove post-condition *)
;                     forall (_: Prims.unit).
;                       (* - Could not prove post-condition *)
;                       (forall (_: Prims.unit).
;                           (* - Could not prove post-condition *)
;                           forall (_: Prims.unit).
;                             (* - Could not prove post-condition *)
;                             forall (pure_result: Prims.unit).
;                               eq.eq (FStar.Seq.Permutation.foldm_snoc m
;                                     (FStar.Seq.Base.append (FStar.Seq.Base.create 1 x) s2))
;                                 (m.mult (FStar.Seq.Permutation.foldm_snoc m
;                                         (FStar.Seq.Base.create 1 x))
;                                     (FStar.Seq.Permutation.foldm_snoc m s2)) ==>
;                               eq.eq (FStar.Seq.Permutation.foldm_snoc m s1)
;                                 (FStar.Seq.Permutation.foldm_snoc m s1) /\
;                               eq.eq (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.cons x s2))
;                                 (m.mult (FStar.Seq.Permutation.foldm_snoc m
;                                         (FStar.Seq.Base.create 1 x))
;                                     (FStar.Seq.Permutation.foldm_snoc m s2))) /\
;                       (forall (any_result:
;                           (_: Prims.unit
;                               -> Prims.squash (FStar.Calc.calc_pack [
;                                         (fun x13 y14 -> eq.eq x13 y14 <: Prims.prop);
;                                         fun x11 y12 -> eq.eq x11 y12 <: Prims.prop
;                                       ]
;                                       (FStar.Seq.Permutation.foldm_snoc m
;                                           (FStar.Seq.Base.append s1 (FStar.Seq.Base.cons x s2)))
;                                       (m.mult (FStar.Seq.Permutation.foldm_snoc m s1)
;                                           (m.mult (FStar.Seq.Permutation.foldm_snoc m
;                                                   (FStar.Seq.Base.create 1 x))
;                                               (FStar.Seq.Permutation.foldm_snoc m s2))))))
;                           (_: Prims.unit).
;                           (* - Could not prove post-condition *)
;                           forall (pure_result: Prims.unit).
;                             eq.eq (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.create 1 x)) x ==>
;                             eq.eq (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.create 1 x)) x /\
;                             eq.eq (FStar.Seq.Permutation.foldm_snoc m s2)
;                               (FStar.Seq.Permutation.foldm_snoc m s2) /\
;                             (forall (pure_result: Prims.unit).
;                                 eq.eq (m.mult (FStar.Seq.Permutation.foldm_snoc m
;                                           (FStar.Seq.Base.create 1 x))
;                                       (FStar.Seq.Permutation.foldm_snoc m s2))
;                                   (m.mult x (FStar.Seq.Permutation.foldm_snoc m s2)) ==>
;                                 eq.eq (FStar.Seq.Permutation.foldm_snoc m s1)
;                                   (FStar.Seq.Permutation.foldm_snoc m s1) /\
;                                 eq.eq (m.mult (FStar.Seq.Permutation.foldm_snoc m
;                                           (FStar.Seq.Base.create 1 x))
;                                       (FStar.Seq.Permutation.foldm_snoc m s2))
;                                   (m.mult x (FStar.Seq.Permutation.foldm_snoc m s2))))) /\
;                 (forall (any_result:
;                     (_: Prims.unit
;                         -> Prims.squash (FStar.Calc.calc_pack [
;                                   (fun x17 y18 -> eq.eq x17 y18 <: Prims.prop);
;                                   (fun x15 y16 -> eq.eq x15 y16 <: Prims.prop);
;                                   (fun x13 y14 -> eq.eq x13 y14 <: Prims.prop);
;                                   fun x11 y12 -> eq.eq x11 y12 <: Prims.prop
;                                 ]
;                                 (FStar.Seq.Permutation.foldm_snoc m
;                                     (FStar.Seq.Base.append s1 (FStar.Seq.Base.cons x s2)))
;                                 (m.mult x
;                                     (m.mult (FStar.Seq.Permutation.foldm_snoc m s1)
;                                         (FStar.Seq.Permutation.foldm_snoc m s2))))))
;                     (_: Prims.unit).
;                     (* - Could not prove post-condition *)
;                     forall (pure_result: Prims.unit).
;                       eq.eq (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.append s1 s2))
;                         (m.mult (FStar.Seq.Permutation.foldm_snoc m s1)
;                             (FStar.Seq.Permutation.foldm_snoc m s2)) ==>
;                       eq.eq x x /\
;                       eq.eq (m.mult (FStar.Seq.Permutation.foldm_snoc m s1)
;                             (FStar.Seq.Permutation.foldm_snoc m s2))
;                         (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.append s1 s2)))) /\
;             (forall (any_result:
;                 (_: Prims.unit
;                     -> Prims.squash (FStar.Calc.calc_pack [
;                               (fun x19 y20 -> eq.eq x19 y20 <: Prims.prop);
;                               (fun x17 y18 -> eq.eq x17 y18 <: Prims.prop);
;                               (fun x15 y16 -> eq.eq x15 y16 <: Prims.prop);
;                               (fun x13 y14 -> eq.eq x13 y14 <: Prims.prop);
;                               fun x11 y12 -> eq.eq x11 y12 <: Prims.prop
;                             ]
;                             (FStar.Seq.Permutation.foldm_snoc m
;                                 (FStar.Seq.Base.append s1 (FStar.Seq.Base.cons x s2)))
;                             (m.mult x
;                                 (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.append s1 s2))))
;                 )).
;                 FStar.Range.labeled FStar.Calc.fsti(80,37-80,50)
;                   "Could not prove that this calc-chain is compatible"
;                   (forall (x: a) (y: a).
;                       (exists (w: a).
;                           (exists (w: a).
;                               (exists (w: a).
;                                   (exists (w: a). (exists (w: a). x == w /\ eq.eq w w) /\ eq.eq w w) /\
;                                   eq.eq w w) /\ eq.eq w w) /\ eq.eq w y) ==>
;                       eq.eq x y) /\
;                 (forall (pure_result: Prims.unit).
;                     eq.eq (FStar.Seq.Permutation.foldm_snoc m
;                           (FStar.Seq.Base.append s1 (FStar.Seq.Base.cons x s2)))
;                       (m.mult x (FStar.Seq.Permutation.foldm_snoc m (FStar.Seq.Base.append s1 s2))) ==>
;                     p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let foldm_snoc3’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___1807))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___1807 @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm uu___1807 @x0 @x1))
       (HasType @x3 (FStar.Seq.Base.seq uu___1807 @x0))
       (HasType @x4 @x0)
       (HasType @x5 (FStar.Seq.Base.seq uu___1807 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(345,4-376,5)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.Seq.Permutation.fst(343,10-344,62); use=FStar.Seq.Permutation.fst(345,4-376,5)
              (or
               label_2
               ;; def=FStar.Seq.Permutation.fst(343,10-344,62); use=FStar.Seq.Permutation.fst(345,4-376,5)
               (Valid
                ;; def=FStar.Seq.Permutation.fst(343,10-344,62); use=FStar.Seq.Permutation.fst(345,4-376,5)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807) @x0)
                   @x1)
                  (FStar.Seq.Permutation.foldm_snoc
                   uu___1807
                   @x0
                   @x1
                   @x2
                   (FStar.Seq.Base.append
                    uu___1807
                    @x0
                    @x3
                    (FStar.Seq.Base.cons uu___1807 @x0 @x4 @x5))))
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1807)
                      @x0)
                     @x1)
                    @x2)
                   @x4)
                  (FStar.Seq.Permutation.foldm_snoc
                   uu___1807
                   @x0
                   @x1
                   @x2
                   (FStar.Seq.Base.append uu___1807 @x0 @x3 @x5)))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(345,4-376,5)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(345,4-376,5)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(345,4-376,5)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(345,4-376,5)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(345,7-345,19)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 Prims.unit)
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,10-30,57); use=FStar.Seq.Permutation.fst(345,7-345,19)
             (forall ((@x8 Term))
              (! (implies
                (HasType @x8 @x0)
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,45-30,56); use=FStar.Seq.Permutation.fst(345,7-345,19)
                (Valid
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,45-30,56); use=FStar.Seq.Permutation.fst(345,7-345,19)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807) @x0)
                    @x1)
                   @x8)
                  @x8)))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807) @x0)
                    @x1)
                   @x8)
                  @x8))
               :qid @query.4))
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,10-31,75); use=FStar.Seq.Permutation.fst(345,7-345,19)
             (forall ((@x8 Term) (@x9 Term))
              (! (implies
                (and
                 (HasType @x8 @x0)
                 (HasType @x9 @x0)
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,47-31,58); use=FStar.Seq.Permutation.fst(345,7-345,19)
                 (Valid
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,47-31,58); use=FStar.Seq.Permutation.fst(345,7-345,19)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807)
                      @x0)
                     @x1)
                    @x8)
                   @x9)))
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,63-31,74); use=FStar.Seq.Permutation.fst(345,7-345,19)
                (Valid
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,63-31,74); use=FStar.Seq.Permutation.fst(345,7-345,19)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807) @x0)
                    @x1)
                   @x9)
                  @x8)))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807) @x0)
                    @x1)
                   @x8)
                  @x9))
               :qid @query.5))
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,10-32,101); use=FStar.Seq.Permutation.fst(345,7-345,19)
             (forall ((@x8 Term) (@x9 Term) (@x10 Term))
              (! (implies
                (and
                 (HasType @x8 @x0)
                 (HasType @x9 @x0)
                 (HasType @x10 @x0)
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,57-32,68); use=FStar.Seq.Permutation.fst(345,7-345,19)
                 (Valid
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,57-32,68); use=FStar.Seq.Permutation.fst(345,7-345,19)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807)
                      @x0)
                     @x1)
                    @x8)
                   @x9))
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,72-32,83); use=FStar.Seq.Permutation.fst(345,7-345,19)
                 (Valid
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,72-32,83); use=FStar.Seq.Permutation.fst(345,7-345,19)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807)
                      @x0)
                     @x1)
                    @x9)
                   @x10)))
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,89-32,100); use=FStar.Seq.Permutation.fst(345,7-345,19)
                (Valid
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,89-32,100); use=FStar.Seq.Permutation.fst(345,7-345,19)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807) @x0)
                    @x1)
                   @x8)
                  @x10)))
               :pattern
                ((ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807) @x0)
                    @x1)
                   @x8)
                  @x9)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807) @x0)
                    @x1)
                   @x9)
                  @x10))
               :qid @query.6)))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(346,4-346,20)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 Prims.unit)
                ;; def=FStar.Seq.Permutation.fst(246,10-246,78); use=FStar.Seq.Permutation.fst(346,4-346,20)
                (forall ((@x9 Term) (@x10 Term))
                 (! (implies
                   (and (HasType @x9 @x0) (HasType @x10 @x0))
                   ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(346,4-346,20)
                   (Valid
                    ;; def=FStar.Seq.Permutation.fst(246,46-246,77); use=FStar.Seq.Permutation.fst(346,4-346,20)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807)
                        @x0)
                       @x1)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1807)
                           @x0)
                          @x1)
                         @x2)
                        @x9)
                       @x10))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1807)
                          @x0)
                         @x1)
                        @x2)
                       @x10)
                      @x9))))
                  :pattern
                   ((ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1807)
                         @x0)
                        @x1)
                       @x2)
                      @x9)
                     @x10))
                  :qid @query.8))
                ;; def=FStar.Seq.Permutation.fst(247,10-247,113); use=FStar.Seq.Permutation.fst(346,4-346,20)
                (forall ((@x9 Term) (@x10 Term) (@x11 Term))
                 (! (implies
                   (and (HasType @x9 @x0) (HasType @x10 @x0) (HasType @x11 @x0))
                   ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(346,4-346,20)
                   (Valid
                    ;; def=FStar.Seq.Permutation.fst(247,59-247,112); use=FStar.Seq.Permutation.fst(346,4-346,20)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807)
                        @x0)
                       @x1)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1807)
                           @x0)
                          @x1)
                         @x2)
                        @x9)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1807)
                            @x0)
                           @x1)
                          @x2)
                         @x10)
                        @x11)))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1807)
                          @x0)
                         @x1)
                        @x2)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1807)
                            @x0)
                           @x1)
                          @x2)
                         @x9)
                        @x10))
                      @x11))))
                  :pattern
                   ((ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1807)
                         @x0)
                        @x1)
                       @x2)
                      @x9)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1807)
                          @x0)
                         @x1)
                        @x2)
                       @x10)
                      @x11)))
                  :qid @query.9))
                ;; def=FStar.Seq.Permutation.fst(248,10-248,75); use=FStar.Seq.Permutation.fst(346,4-346,20)
                (forall ((@x9 Term))
                 (! (implies
                   (HasType @x9 @x0)
                   ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(346,4-346,20)
                   (Valid
                    ;; def=FStar.Seq.Permutation.fst(248,49-248,74); use=FStar.Seq.Permutation.fst(346,4-346,20)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807)
                        @x0)
                       @x1)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1807)
                           @x0)
                          @x1)
                         @x2)
                        @x9)
                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit uu___1807 @x0 @x1 @x2)))
                     @x9)))
                  :pattern
                   ((ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1807)
                         @x0)
                        @x1)
                       @x2)
                      @x9)
                     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit uu___1807 @x0 @x1 @x2)))
                  :qid @query.10)))
               ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(345,4-376,5)
               (and
                ;; def=FStar.Seq.Permutation.fst(345,4-376,5); use=FStar.Seq.Permutation.fst(345,4-376,5)
                (forall ((@x9 Term))
                 (! (implies
                   (HasType @x9 Prims.unit)
                   ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(347,4-376,5)
                   (and
                    ;; def=FStar.Seq.Permutation.fst(347,4-376,5); use=FStar.Seq.Permutation.fst(347,4-376,5)
                    (forall ((@x10 Term))
                     (! (implies
                       (HasType @x10 Prims.unit)
                       ;; def=FStar.Seq.Permutation.fst(347,4-376,5); use=FStar.Seq.Permutation.fst(347,4-376,5)
                       (forall ((@x11 Term))
                        (! (implies
                          (HasType @x11 Prims.unit)
                          ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(347,4-376,5)
                          (and
                           ;; def=FStar.Seq.Permutation.fst(347,4-376,5); use=FStar.Seq.Permutation.fst(347,4-376,5)
                           (forall ((@x12 Term))
                            (! (implies
                              (HasType @x12 Prims.unit)
                              ;; def=FStar.Seq.Permutation.fst(347,4-376,5); use=FStar.Seq.Permutation.fst(347,4-376,5)
                              (forall ((@x13 Term))
                               (! (implies
                                 (HasType @x13 Prims.unit)
                                 ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(352,16-352,33)
                                 (forall ((@x14 Term))
                                  (! (implies
                                    (and
                                     (HasType @x14 Prims.unit)
                                     ;; def=FStar.Seq.Permutation.fsti(88,13-89,63); use=FStar.Seq.Permutation.fst(352,16-352,33)
                                     (Valid
                                      ;; def=FStar.Seq.Permutation.fsti(88,13-89,63); use=FStar.Seq.Permutation.fst(352,16-352,33)
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                           uu___1807)
                                          @x0)
                                         @x1)
                                        (FStar.Seq.Permutation.foldm_snoc
                                         uu___1807
                                         @x0
                                         @x1
                                         @x2
                                         (FStar.Seq.Base.append
                                          uu___1807
                                          @x0
                                          (FStar.Seq.Base.create uu___1807 @x0 (BoxInt 1) @x4)
                                          @x5)))
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                             uu___1807)
                                            @x0)
                                           @x1)
                                          @x2)
                                         (FStar.Seq.Permutation.foldm_snoc
                                          uu___1807
                                          @x0
                                          @x1
                                          @x2
                                          (FStar.Seq.Base.create uu___1807 @x0 (BoxInt 1) @x4)))
                                        (FStar.Seq.Permutation.foldm_snoc uu___1807 @x0 @x1 @x2 @x5)))))
                                    ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,60-57,96); use=FStar.Seq.Permutation.fst(353,18-353,28)
                                    (and
                                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(353,18-353,28)
                                     (or
                                      label_3
                                      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(353,18-353,28)
                                      (Valid
                                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(353,18-353,28)
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                            uu___1807)
                                           @x0)
                                          @x1)
                                         (FStar.Seq.Permutation.foldm_snoc uu___1807 @x0 @x1 @x2 @x3))
                                        (FStar.Seq.Permutation.foldm_snoc uu___1807 @x0 @x1 @x2 @x3))))
                                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(353,18-353,28)
                                     (or
                                      label_4
                                      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(353,18-353,28)
                                      (Valid
                                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(353,18-353,28)
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                            uu___1807)
                                           @x0)
                                          @x1)
                                         (FStar.Seq.Permutation.foldm_snoc
                                          uu___1807
                                          @x0
                                          @x1
                                          @x2
                                          (FStar.Seq.Base.cons uu___1807 @x0 @x4 @x5)))
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                              uu___1807)
                                             @x0)
                                            @x1)
                                           @x2)
                                          (FStar.Seq.Permutation.foldm_snoc
                                           uu___1807
                                           @x0
                                           @x1
                                           @x2
                                           (FStar.Seq.Base.create uu___1807 @x0 (BoxInt 1) @x4)))
                                         (FStar.Seq.Permutation.foldm_snoc uu___1807 @x0 @x1 @x2 @x5)))))))
                                   :qid @query.16)))
                                :qid @query.15)))
                             :qid @query.14))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(347,4-376,5)
                           (forall ((@x12 Term))
                            (! (implies
                              (HasType
                               @x12
                               (Tm_arrow_b65392dce07c00be7e7130839b8fd271
                                uu___1807
                                @x0
                                @x1
                                @x2
                                @x3
                                @x4
                                @x5))
                              ;; def=FStar.Seq.Permutation.fst(347,4-376,5); use=FStar.Seq.Permutation.fst(347,4-376,5)
                              (forall ((@x13 Term))
                               (! (implies
                                 (HasType @x13 Prims.unit)
                                 ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(358,16-358,36)
                                 (forall ((@x14 Term))
                                  (! (implies
                                    (and
                                     (HasType @x14 Prims.unit)
                                     ;; def=FStar.Seq.Permutation.fsti(82,10-82,51); use=FStar.Seq.Permutation.fst(358,16-358,36)
                                     (Valid
                                      ;; def=FStar.Seq.Permutation.fsti(82,10-82,51); use=FStar.Seq.Permutation.fst(358,16-358,36)
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                           uu___1807)
                                          @x0)
                                         @x1)
                                        (FStar.Seq.Permutation.foldm_snoc
                                         uu___1807
                                         @x0
                                         @x1
                                         @x2
                                         (FStar.Seq.Base.create uu___1807 @x0 (BoxInt 1) @x4)))
                                       @x4)))
                                    ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Permutation.fst(359,18-359,28)
                                    (and
                                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(359,18-359,28)
                                     (or
                                      label_5
                                      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(359,18-359,28)
                                      (Valid
                                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(359,18-359,28)
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                            uu___1807)
                                           @x0)
                                          @x1)
                                         (FStar.Seq.Permutation.foldm_snoc
                                          uu___1807
                                          @x0
                                          @x1
                                          @x2
                                          (FStar.Seq.Base.create uu___1807 @x0 (BoxInt 1) @x4)))
                                        @x4)))
                                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(359,18-359,28)
                                     (or
                                      label_6
                                      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(359,18-359,28)
                                      (Valid
                                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(359,18-359,28)
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                            uu___1807)
                                           @x0)
                                          @x1)
                                         (FStar.Seq.Permutation.foldm_snoc uu___1807 @x0 @x1 @x2 @x5))
                                        (FStar.Seq.Permutation.foldm_snoc uu___1807 @x0 @x1 @x2 @x5))))
                                     ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(359,18-359,28)
                                     (forall ((@x15 Term))
                                      (! (implies
                                        (and
                                         (HasType @x15 Prims.unit)
                                         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Seq.Permutation.fst(359,18-359,28)
                                         (Valid
                                          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Seq.Permutation.fst(359,18-359,28)
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                               uu___1807)
                                              @x0)
                                             @x1)
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                  uu___1807)
                                                 @x0)
                                                @x1)
                                               @x2)
                                              (FStar.Seq.Permutation.foldm_snoc
                                               uu___1807
                                               @x0
                                               @x1
                                               @x2
                                               (FStar.Seq.Base.create uu___1807 @x0 (BoxInt 1) @x4)))
                                             (FStar.Seq.Permutation.foldm_snoc
                                              uu___1807
                                              @x0
                                              @x1
                                              @x2
                                              @x5)))
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                 uu___1807)
                                                @x0)
                                               @x1)
                                              @x2)
                                             @x4)
                                            (FStar.Seq.Permutation.foldm_snoc
                                             uu___1807
                                             @x0
                                             @x1
                                             @x2
                                             @x5)))))
                                        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,60-57,96); use=FStar.Seq.Permutation.fst(363,18-363,28)
                                        (and
                                         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(363,18-363,28)
                                         (or
                                          label_7
                                          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(363,18-363,28)
                                          (Valid
                                           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(363,18-363,28)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                uu___1807)
                                               @x0)
                                              @x1)
                                             (FStar.Seq.Permutation.foldm_snoc
                                              uu___1807
                                              @x0
                                              @x1
                                              @x2
                                              @x3))
                                            (FStar.Seq.Permutation.foldm_snoc
                                             uu___1807
                                             @x0
                                             @x1
                                             @x2
                                             @x3))))
                                         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(363,18-363,28)
                                         (or
                                          label_8
                                          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(363,18-363,28)
                                          (Valid
                                           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(363,18-363,28)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                uu___1807)
                                               @x0)
                                              @x1)
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                   uu___1807)
                                                  @x0)
                                                 @x1)
                                                @x2)
                                               (FStar.Seq.Permutation.foldm_snoc
                                                uu___1807
                                                @x0
                                                @x1
                                                @x2
                                                (FStar.Seq.Base.create uu___1807 @x0 (BoxInt 1) @x4)))
                                              (FStar.Seq.Permutation.foldm_snoc
                                               uu___1807
                                               @x0
                                               @x1
                                               @x2
                                               @x5)))
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                                  uu___1807)
                                                 @x0)
                                                @x1)
                                               @x2)
                                              @x4)
                                             (FStar.Seq.Permutation.foldm_snoc
                                              uu___1807
                                              @x0
                                              @x1
                                              @x2
                                              @x5)))))))
                                       :qid @query.20))))
                                   :qid @query.19)))
                                :qid @query.18)))
                             :qid @query.17))))
                         :qid @query.13)))
                      :qid @query.12))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(347,4-376,5)
                    (forall ((@x10 Term))
                     (! (implies
                       (HasType
                        @x10
                        (Tm_arrow_01392d8ac78fed2406540e0b75a7124d uu___1807 @x0 @x1 @x2 @x3 @x4 @x5))
                       ;; def=FStar.Seq.Permutation.fst(347,4-376,5); use=FStar.Seq.Permutation.fst(347,4-376,5)
                       (forall ((@x11 Term))
                        (! (implies
                          (HasType @x11 Prims.unit)
                          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(370,16-370,33)
                          (forall ((@x12 Term))
                           (! (implies
                             (and
                              (HasType @x12 Prims.unit)
                              ;; def=FStar.Seq.Permutation.fsti(88,13-89,63); use=FStar.Seq.Permutation.fst(370,16-370,33)
                              (Valid
                               ;; def=FStar.Seq.Permutation.fsti(88,13-89,63); use=FStar.Seq.Permutation.fst(370,16-370,33)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                    uu___1807)
                                   @x0)
                                  @x1)
                                 (FStar.Seq.Permutation.foldm_snoc
                                  uu___1807
                                  @x0
                                  @x1
                                  @x2
                                  (FStar.Seq.Base.append uu___1807 @x0 @x3 @x5)))
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                      uu___1807)
                                     @x0)
                                    @x1)
                                   @x2)
                                  (FStar.Seq.Permutation.foldm_snoc uu___1807 @x0 @x1 @x2 @x3))
                                 (FStar.Seq.Permutation.foldm_snoc uu___1807 @x0 @x1 @x2 @x5)))))
                             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,60-57,96); use=FStar.Seq.Permutation.fst(371,18-371,28)
                             (and
                              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(371,18-371,28)
                              (or
                               label_9
                               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(371,18-371,28)
                               (Valid
                                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Seq.Permutation.fst(371,18-371,28)
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                     uu___1807)
                                    @x0)
                                   @x1)
                                  @x4)
                                 @x4)))
                              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(371,18-371,28)
                              (or
                               label_10
                               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(371,18-371,28)
                               (Valid
                                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Seq.Permutation.fst(371,18-371,28)
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                     uu___1807)
                                    @x0)
                                   @x1)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok
                                        uu___1807)
                                       @x0)
                                      @x1)
                                     @x2)
                                    (FStar.Seq.Permutation.foldm_snoc uu___1807 @x0 @x1 @x2 @x3))
                                   (FStar.Seq.Permutation.foldm_snoc uu___1807 @x0 @x1 @x2 @x5)))
                                 (FStar.Seq.Permutation.foldm_snoc
                                  uu___1807
                                  @x0
                                  @x1
                                  @x2
                                  (FStar.Seq.Base.append uu___1807 @x0 @x3 @x5)))))))
                            :qid @query.23)))
                         :qid @query.22)))
                      :qid @query.21))))
                  :qid @query.11))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(345,4-376,5)
                (forall ((@x9 Term))
                 (! (implies
                   (HasType
                    @x9
                    (Tm_arrow_4b1c7be8007f7434d47fe299ba8b58f8 uu___1807 @x0 @x1 @x2 @x3 @x4 @x5))
                   ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Permutation.fst(345,4-376,5)
                   (and
                    ;; def=FStar.Calc.fsti(43,4-43,55); use=FStar.Calc.fsti(43,4-43,55)
                    (forall ((@x10 Term) (@x11 Term))
                     (! (implies
                       (and
                        (HasType @x10 @x0)
                        (HasType @x11 @x0)
                        ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                        (exists ((@x12 Term))
                         (! (and
                           (HasType @x12 @x0)
                           ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                           (exists ((@x13 Term))
                            (! (and
                              (HasType @x13 @x0)
                              ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                              (exists ((@x14 Term))
                               (! (and
                                 (HasType @x14 @x0)
                                 ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                                 (exists ((@x15 Term))
                                  (! (and
                                    (HasType @x15 @x0)
                                    ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                                    (exists ((@x16 Term))
                                     (! (and
                                       (HasType @x16 @x0)
                                       ;; def=FStar.Calc.fsti(36,12-36,18); use=FStar.Calc.fsti(36,12-36,18)
                                       (= @x10 @x16)
                                       ;; def=FStar.Seq.Permutation.fst(350,6-350,13); use=FStar.Seq.Permutation.fst(345,4-376,5)
                                       (Valid
                                        ;; def=FStar.Seq.Permutation.fst(350,6-350,13); use=FStar.Seq.Permutation.fst(345,4-376,5)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                             uu___1807)
                                            @x0)
                                           @x1)
                                          @x16)
                                         @x15)))
                                      :qid @query.30))
                                    ;; def=FStar.Seq.Permutation.fst(352,6-352,13); use=FStar.Seq.Permutation.fst(345,4-376,5)
                                    (Valid
                                     ;; def=FStar.Seq.Permutation.fst(352,6-352,13); use=FStar.Seq.Permutation.fst(345,4-376,5)
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                          uu___1807)
                                         @x0)
                                        @x1)
                                       @x15)
                                      @x14)))
                                   :qid @query.29))
                                 ;; def=FStar.Seq.Permutation.fst(358,6-358,13); use=FStar.Seq.Permutation.fst(345,4-376,5)
                                 (Valid
                                  ;; def=FStar.Seq.Permutation.fst(358,6-358,13); use=FStar.Seq.Permutation.fst(345,4-376,5)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                       uu___1807)
                                      @x0)
                                     @x1)
                                    @x14)
                                   @x13)))
                                :qid @query.28))
                              ;; def=FStar.Seq.Permutation.fst(368,6-368,13); use=FStar.Seq.Permutation.fst(345,4-376,5)
                              (Valid
                               ;; def=FStar.Seq.Permutation.fst(368,6-368,13); use=FStar.Seq.Permutation.fst(345,4-376,5)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                    uu___1807)
                                   @x0)
                                  @x1)
                                 @x13)
                                @x12)))
                             :qid @query.27))
                           ;; def=FStar.Seq.Permutation.fst(370,6-370,13); use=FStar.Seq.Permutation.fst(345,4-376,5)
                           (Valid
                            ;; def=FStar.Seq.Permutation.fst(370,6-370,13); use=FStar.Seq.Permutation.fst(345,4-376,5)
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807)
                                @x0)
                               @x1)
                              @x12)
                             @x11)))
                          :qid @query.26)))
                       ;; def=FStar.Seq.Permutation.fst(347,9-347,16); use=FStar.Seq.Permutation.fst(345,4-376,5)
                       (or
                        label_11
                        ;; def=FStar.Seq.Permutation.fst(347,9-347,16); use=FStar.Seq.Permutation.fst(345,4-376,5)
                        (Valid
                         ;; def=FStar.Seq.Permutation.fst(347,9-347,16); use=FStar.Seq.Permutation.fst(345,4-376,5)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807)
                             @x0)
                            @x1)
                           @x10)
                          @x11))))
                      :qid @query.25))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(345,4-376,5)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType @x10 Prims.unit)
                        ;; def=FStar.Seq.Permutation.fst(347,9-347,16); use=FStar.Seq.Permutation.fst(345,4-376,5)
                        (Valid
                         ;; def=FStar.Seq.Permutation.fst(347,9-347,16); use=FStar.Seq.Permutation.fst(345,4-376,5)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___1807)
                             @x0)
                            @x1)
                           (FStar.Seq.Permutation.foldm_snoc
                            uu___1807
                            @x0
                            @x1
                            @x2
                            (FStar.Seq.Base.append
                             uu___1807
                             @x0
                             @x3
                             (FStar.Seq.Base.cons uu___1807 @x0 @x4 @x5))))
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok uu___1807)
                               @x0)
                              @x1)
                             @x2)
                            @x4)
                           (FStar.Seq.Permutation.foldm_snoc
                            uu___1807
                            @x0
                            @x1
                            @x2
                            (FStar.Seq.Base.append uu___1807 @x0 @x3 @x5))))))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(345,4-376,5)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Permutation.fst(345,4-376,5)
                        (ApplyTT @x6 @x10)))
                      :qid @query.31))))
                  :qid @query.24))))
              :qid @query.7)))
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

; QUERY ID: (FStar.Seq.Permutation.foldm_snoc3, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Properties.head (Universe Term Term) Term)
(declare-fun Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 (Universe Term) Term)
; Equation for FStar.Seq.Properties.head
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Seq.Properties.head @u0 @x1 @x2) (FStar.Seq.Base.index @u0 @x1 @x2 (BoxInt 0)))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.head))
  :named equation_FStar.Seq.Properties.head))
; haseq for Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1))))
    :qid haseqTm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named haseqTm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Properties.fsti(40,28-40,40)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named refinement_interpretation_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named refinement_kinding_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (HasType (FStar.Seq.Properties.head @u0 @x1 @x2) @x1))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.head))
  :named typing_FStar.Seq.Properties.head))
(push) ;; push{1
; universe local constant
(declare-fun uu___124 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type) (s: FStar.Seq.Base.seq a) (i: Prims.nat{i < FStar.Seq.Base.length s}).
;   (* - Could not prove post-condition *)
;   (i < FStar.Seq.Base.length s ==> 0 <= i /\ i <= FStar.Seq.Base.length s) /\
;   (forall (any_result: i: Prims.nat{i < FStar.Seq.Base.length s}).
;       i == any_result ==>
;       (forall (any_result: FStar.Seq.Base.seq a & FStar.Seq.Base.seq a).
;           FStar.Seq.Properties.split s i == any_result ==>
;           (forall (b: FStar.Seq.Base.seq a) (b: FStar.Seq.Base.seq a).
;               any_result == (b, b) ==>
;               FStar.Seq.Base.length b > 0 /\
;               (forall (any_result: FStar.Seq.Base.seq a).
;                   b == any_result ==>
;                   (forall (any_result: a).
;                       FStar.Seq.Properties.head b == any_result ==> FStar.Seq.Base.length b > 0)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let remove_i’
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
       (HasType @x0 (Tm_type uu___124))
       (HasType @x1 (FStar.Seq.Base.seq uu___124 @x0))
       (HasType @x2 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___124 @x0 @x1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(382,3-383,44)
      (and
       (implies
        ;; def=FStar.Seq.Permutation.fst(380,33-380,49); use=FStar.Seq.Permutation.fst(382,29-382,30)
        (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (FStar.Seq.Base.length uu___124 @x0 @x1)))
        ;; def=FStar.Seq.Properties.fsti(56,37-56,62); use=FStar.Seq.Permutation.fst(382,29-382,30)
        (and
         ;; def=FStar.Seq.Properties.fsti(56,38-56,44); use=FStar.Seq.Permutation.fst(382,29-382,30)
         (or
          label_1
          ;; def=FStar.Seq.Properties.fsti(56,38-56,44); use=FStar.Seq.Permutation.fst(382,29-382,30)
          (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x2)))
         ;; def=FStar.Seq.Properties.fsti(56,48-56,61); use=FStar.Seq.Permutation.fst(382,29-382,30)
         (or
          label_2
          ;; def=FStar.Seq.Properties.fsti(56,48-56,61); use=FStar.Seq.Permutation.fst(382,29-382,30)
          (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (FStar.Seq.Base.length uu___124 @x0 @x1))))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(382,3-383,44)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___124 @x0 @x1))
           ;; def=FStar.Seq.Properties.fsti(56,31-56,32); use=FStar.Seq.Permutation.fst(382,3-383,44)
           (= @x2 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(382,3-383,44)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType
               @x4
               (FStar.Pervasives.Native.tuple2
                uu___124
                uu___124
                (FStar.Seq.Base.seq uu___124 @x0)
                (FStar.Seq.Base.seq uu___124 @x0)))
              ;; def=FStar.Seq.Permutation.fst(382,8-382,30); use=FStar.Seq.Permutation.fst(382,8-382,30)
              (= (FStar.Seq.Properties.split uu___124 @x0 @x1 @x2) @x4))
             ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(382,3-383,44)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 (FStar.Seq.Base.seq uu___124 @x0))
                ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(382,3-383,44)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 (FStar.Seq.Base.seq uu___124 @x0))
                    ;; def=FStar.Seq.Permutation.fst(382,8-382,14); use=FStar.Seq.Permutation.fst(382,8-382,14)
                    (=
                     @x4
                     (FStar.Pervasives.Native.Mktuple2
                      uu___124
                      uu___124
                      (FStar.Seq.Base.seq uu___124 @x0)
                      (FStar.Seq.Base.seq uu___124 @x0)
                      @x5
                      @x6)))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(382,3-383,44)
                   (and
                    ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Permutation.fst(383,13-383,15)
                    (or
                     label_3
                     ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Permutation.fst(383,13-383,15)
                     (>
                      (BoxInt_proj_0 (FStar.Seq.Base.length uu___124 @x0 @x6))
                      (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(382,3-383,44)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 (FStar.Seq.Base.seq uu___124 @x0))
                        ;; def=FStar.Seq.Properties.fsti(40,20-40,21); use=FStar.Seq.Permutation.fst(382,3-383,44)
                        (= @x6 @x7))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(382,3-383,44)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 @x0)
                           ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Seq.Permutation.fst(382,3-383,44)
                           (= (FStar.Seq.Properties.head uu___124 @x0 @x6) @x8))
                          ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Permutation.fst(383,41-383,43)
                          (or
                           label_4
                           ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Permutation.fst(383,41-383,43)
                           (>
                            (BoxInt_proj_0 (FStar.Seq.Base.length uu___124 @x0 @x6))
                            (BoxInt_proj_0 (BoxInt 0)))))
                         :qid @query.6)))
                      :qid @query.5))))
                  :qid @query.4)))
               :qid @query.3)))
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

; QUERY ID: (FStar.Seq.Permutation.remove_i, 1)
; STATUS: unsat
