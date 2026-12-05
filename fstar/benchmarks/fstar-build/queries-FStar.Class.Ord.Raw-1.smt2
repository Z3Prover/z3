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
(declare-fun FStar.Class.Eq.Raw.Mkdeq (Universe Term Term) Term)
; Projector
(declare-fun FStar.Class.Eq.Raw.Mkdeq_@0 (Term) Universe)
; Projector
(declare-fun FStar.Class.Eq.Raw.Mkdeq_@a (Term) Term)
; Projector
(declare-fun FStar.Class.Eq.Raw.Mkdeq_@eq (Term) Term)
; Constructor
(declare-fun FStar.Class.Eq.Raw.deq (Universe Term) Term)
; token
(declare-fun FStar.Class.Eq.Raw.deq@tok (Universe) Term)
; Constructor
(declare-fun FStar.Class.Ord.Raw.Mkord (Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Class.Ord.Raw.Mkord_@0 (Term) Universe)
; Projector
(declare-fun FStar.Class.Ord.Raw.Mkord_@a (Term) Term)
; Projector
(declare-fun FStar.Class.Ord.Raw.Mkord_@cmp (Term) Term)
; Projector
(declare-fun FStar.Class.Ord.Raw.Mkord_@super (Term) Term)
(declare-fun FStar.Class.Ord.Raw.__proj__Mkord__item__cmp (Universe Term Term) Term)
(declare-fun FStar.Class.Ord.Raw.cmp (Universe Term) Term)
(declare-fun FStar.Class.Ord.Raw.cmp@tok (Universe) Term)
; Constructor
(declare-fun FStar.Class.Ord.Raw.ord (Universe Term) Term)
; token
(declare-fun FStar.Class.Ord.Raw.ord@tok (Universe) Term)
; Constructor
(declare-fun FStar.Order.Eq () Term)
; data constructor proxy: FStar.Order.Eq
(declare-fun FStar.Order.Eq@tok () Term)
; Constructor
(declare-fun FStar.Order.Gt () Term)
; data constructor proxy: FStar.Order.Gt
(declare-fun FStar.Order.Gt@tok () Term)
; Constructor
(declare-fun FStar.Order.Lt () Term)
; data constructor proxy: FStar.Order.Lt
(declare-fun FStar.Order.Lt@tok () Term)
; Constructor
(declare-fun FStar.Order.order () Term)
(declare-fun FStar.Order.uu___is_Eq (Term) Term)
(declare-fun FStar.Order.uu___is_Gt (Term) Term)
(declare-fun FStar.Order.uu___is_Lt (Term) Term)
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
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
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
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Tm_abs_096694d0e928cee2125a705192f338e2 (Universe Term) Term)
; _: 'a -> _: 'a -> order
(declare-fun Tm_arrow_27cc418849843b85d0602c792e95b965 (Term Universe) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_89658856f370356e96101c71b04a880c (Term Universe) Term)
; _: a -> order
(declare-fun Tm_arrow_9b3451d3516d9a212e38d594e21576fc (Term Universe) Term)
; {| projectee: ord a |} -> _: a -> _: a -> order
(declare-fun Tm_arrow_aca7228aed356ee1127b2dd8847c8667 (Universe Term) Term)
; _: a -> _: a -> order
(declare-fun Tm_arrow_d7b55d75b2c1754734d0541303291905 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; {| projectee: ord a |} -> _: a -> _: a -> order
(declare-fun Tm_arrow_f0df80e1c7baaa88f9734eb491e18f53 (Universe) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Class.Eq.Raw.Mkdeq ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 110)
  (=
   __@x0
   (FStar.Class.Eq.Raw.Mkdeq
    (FStar.Class.Eq.Raw.Mkdeq_@0 __@x0)
    (FStar.Class.Eq.Raw.Mkdeq_@a __@x0)
    (FStar.Class.Eq.Raw.Mkdeq_@eq __@x0)))))
; Discriminator definition
(define-fun is-FStar.Class.Ord.Raw.Mkord ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 113)
  (=
   __@x0
   (FStar.Class.Ord.Raw.Mkord
    (FStar.Class.Ord.Raw.Mkord_@0 __@x0)
    (FStar.Class.Ord.Raw.Mkord_@a __@x0)
    (FStar.Class.Ord.Raw.Mkord_@super __@x0)
    (FStar.Class.Ord.Raw.Mkord_@cmp __@x0)))))
; Discriminator definition
(define-fun is-FStar.Order.Eq ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 FStar.Order.Eq)))
; Discriminator definition
(define-fun is-FStar.Order.Gt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 111) (= __@x0 FStar.Order.Gt)))
; Discriminator definition
(define-fun is-FStar.Order.Lt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 107) (= __@x0 FStar.Order.Lt)))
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
; kick_partial_app
;;; Fact-ids: Name FStar.Class.Ord.Raw.op_Less_Question; Namespace FStar.Class.Ord.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Ord.Raw.cmp @u0 @x1) (ApplyTT (FStar.Class.Ord.Raw.cmp@tok @u0) @x1))
    :pattern ((FStar.Class.Ord.Raw.cmp @u0 @x1))
    :qid @kick_partial_app_58ba6b87ca0197bdf4108c2b4588f971))
  :named @kick_partial_app_58ba6b87ca0197bdf4108c2b4588f971))
; interpretation_Tm_arrow_9b3451d3516d9a212e38d594e21576fc
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,11-10,23); use=FStar.Class.Ord.Raw.fsti(8,11-10,5)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9b3451d3516d9a212e38d594e21576fc @x1 @u2))
     (and
      ;; def=FStar.Class.Ord.Raw.fsti(8,11-10,23); use=FStar.Class.Ord.Raw.fsti(8,11-10,5)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) FStar.Order.order))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_9b3451d3516d9a212e38d594e21576fc.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9b3451d3516d9a212e38d594e21576fc @x1 @u2)))
    :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_9b3451d3516d9a212e38d594e21576fc))
  :named FStar.Class.Ord.Raw_interpretation_Tm_arrow_9b3451d3516d9a212e38d594e21576fc))
; interpretation_Tm_arrow_aca7228aed356ee1127b2dd8847c8667
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-10,23); use=FStar.Class.Ord.Raw.fsti(8,11-10,5)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_aca7228aed356ee1127b2dd8847c8667 @u1 @x2))
     (and
      ;; def=FStar.Class.Ord.Raw.fsti(8,6-10,23); use=FStar.Class.Ord.Raw.fsti(8,11-10,5)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Class.Ord.Raw.ord @u1 @x2))
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_d7b55d75b2c1754734d0541303291905 @x2 @u1)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_aca7228aed356ee1127b2dd8847c8667.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_aca7228aed356ee1127b2dd8847c8667 @u1 @x2)))
    :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_aca7228aed356ee1127b2dd8847c8667))
  :named FStar.Class.Ord.Raw_interpretation_Tm_arrow_aca7228aed356ee1127b2dd8847c8667))
; interpretation_Tm_arrow_d7b55d75b2c1754734d0541303291905
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,11-10,23); use=FStar.Class.Ord.Raw.fsti(8,11-10,5)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d7b55d75b2c1754734d0541303291905 @x1 @u2))
     (and
      ;; def=FStar.Class.Ord.Raw.fsti(8,11-10,23); use=FStar.Class.Ord.Raw.fsti(8,11-10,5)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_9b3451d3516d9a212e38d594e21576fc @x1 @u2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_d7b55d75b2c1754734d0541303291905.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d7b55d75b2c1754734d0541303291905 @x1 @u2)))
    :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_d7b55d75b2c1754734d0541303291905))
  :named FStar.Class.Ord.Raw_interpretation_Tm_arrow_d7b55d75b2c1754734d0541303291905))
; interpretation_Tm_arrow_f0df80e1c7baaa88f9734eb491e18f53
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-10,23); use=FStar.Class.Ord.Raw.fsti(8,11-10,5)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f0df80e1c7baaa88f9734eb491e18f53 @u1))
     (and
      ;; def=FStar.Class.Ord.Raw.fsti(8,6-10,23); use=FStar.Class.Ord.Raw.fsti(8,11-10,5)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_aca7228aed356ee1127b2dd8847c8667 @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_f0df80e1c7baaa88f9734eb491e18f53.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f0df80e1c7baaa88f9734eb491e18f53 @u1)))
    :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_f0df80e1c7baaa88f9734eb491e18f53))
  :named FStar.Class.Ord.Raw_interpretation_Tm_arrow_f0df80e1c7baaa88f9734eb491e18f53))
; interpretation_Tm_arrow_89658856f370356e96101c71b04a880c
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u2))
     (and
      ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u2)))
    :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c))
  :named FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c))
; interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965
;;; Fact-ids: Name FStar.Order.compare_option; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(80,34-80,66); use=FStar.Order.fst(80,22-81,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x1 @u2))
     (and
      ;; def=FStar.Order.fst(80,34-80,66); use=FStar.Order.fst(80,22-81,18)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) FStar.Order.order))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965.1))
      (IsTotFun @x0)
      ;; def=FStar.Order.fst(80,34-80,66); use=FStar.Order.fst(80,22-81,18)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x1 @u2)))
    :qid FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965))
  :named FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965))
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
; Assumption: FStar.Order.order__uu___haseq
;;; Fact-ids: Name FStar.Order.order__uu___haseq; Namespace FStar.Order
(assert
 (! (Valid (Prims.hasEq U_zero FStar.Order.order)) :named assumption_FStar.Order.order__uu___haseq))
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
; Constructor distinct
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 110 (Term_constr_id (FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2)))
    :pattern ((FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Class.Eq.Raw.Mkdeq))
  :named constructor_distinct_FStar.Class.Eq.Raw.Mkdeq))
; Constructor distinct
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Class.Eq.Raw.deq @u0 @x1)))
    :pattern ((FStar.Class.Eq.Raw.deq @u0 @x1))
    :qid constructor_distinct_FStar.Class.Eq.Raw.deq))
  :named constructor_distinct_FStar.Class.Eq.Raw.deq))
; Constructor distinct
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 113 (Term_constr_id (FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.Class.Ord.Raw.Mkord))
  :named constructor_distinct_FStar.Class.Ord.Raw.Mkord))
; Constructor distinct
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 104 (Term_constr_id (FStar.Class.Ord.Raw.ord @u0 @x1)))
    :pattern ((FStar.Class.Ord.Raw.ord @u0 @x1))
    :qid constructor_distinct_FStar.Class.Ord.Raw.ord))
  :named constructor_distinct_FStar.Class.Ord.Raw.ord))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 109 (Term_constr_id FStar.Order.Eq)) :named constructor_distinct_FStar.Order.Eq))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 111 (Term_constr_id FStar.Order.Gt)) :named constructor_distinct_FStar.Order.Gt))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 107 (Term_constr_id FStar.Order.Lt)) :named constructor_distinct_FStar.Order.Lt))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 101 (Term_constr_id FStar.Order.order)) :named constructor_distinct_FStar.Order.order))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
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
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3)
      (FStar.Class.Eq.Raw.deq @u1 @x4))
     (and
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x4 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3)
       (FStar.Class.Eq.Raw.deq @u1 @x4)))
    :qid data_elim_FStar.Class.Eq.Raw.Mkdeq))
  :named data_elim_FStar.Class.Eq.Raw.Mkdeq))
; data constructor typing elim
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4)
      (FStar.Class.Ord.Raw.ord @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Class.Eq.Raw.deq @u1 @x5))
      (HasTypeFuel @u0 @x4 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x5 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4)
       (FStar.Class.Ord.Raw.ord @u1 @x5)))
    :qid data_elim_FStar.Class.Ord.Raw.Mkord))
  :named data_elim_FStar.Class.Ord.Raw.Mkord))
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
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1)))
     (HasTypeFuel @u0 (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3) (FStar.Class.Eq.Raw.deq @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3) (FStar.Class.Eq.Raw.deq @u1 @x2)))
    :qid data_typing_intro_FStar.Class.Eq.Raw.Mkdeq@tok))
  :named data_typing_intro_FStar.Class.Eq.Raw.Mkdeq@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Class.Eq.Raw.deq @u1 @x2))
      (HasTypeFuel @u0 @x4 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x2 @u1)))
     (HasTypeFuel @u0 (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4) (FStar.Class.Ord.Raw.ord @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4) (FStar.Class.Ord.Raw.ord @u1 @x2)))
    :qid data_typing_intro_FStar.Class.Ord.Raw.Mkord@tok))
  :named data_typing_intro_FStar.Class.Ord.Raw.Mkord@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,20-19,22); use=FStar.Order.fst(19,20-19,22)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Order.Eq FStar.Order.order)
    :pattern ((HasTypeFuel @u0 FStar.Order.Eq FStar.Order.order))
    :qid data_typing_intro_FStar.Order.Eq@tok))
  :named data_typing_intro_FStar.Order.Eq@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,25-19,27); use=FStar.Order.fst(19,25-19,27)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Order.Gt FStar.Order.order)
    :pattern ((HasTypeFuel @u0 FStar.Order.Gt FStar.Order.order))
    :qid data_typing_intro_FStar.Order.Gt@tok))
  :named data_typing_intro_FStar.Order.Gt@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,15-19,17); use=FStar.Order.fst(19,15-19,17)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Order.Lt FStar.Order.order)
    :pattern ((HasTypeFuel @u0 FStar.Order.Lt FStar.Order.order))
    :qid data_typing_intro_FStar.Order.Lt@tok))
  :named data_typing_intro_FStar.Order.Lt@tok))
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
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4)
     (Prims.l_and (Prims.eq2 (U_succ @u0) (Tm_type @u0) @x1 @x2) (Prims.eq2 @u0 @x1 @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_Prims.op_Equals_Equals_Equals))
  :named defn_equation_Prims.op_Equals_Equals_Equals))
; Discriminator equation
;;; Fact-ids: Name FStar.Order.uu___is_Eq; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,20-19,22); use=FStar.Order.fst(19,20-19,22)
  (forall ((@x0 Term))
   (! (= (FStar.Order.uu___is_Eq @x0) (BoxBool (is-FStar.Order.Eq @x0)))
    :pattern ((FStar.Order.uu___is_Eq @x0))
    :qid disc_equation_FStar.Order.Eq))
  :named disc_equation_FStar.Order.Eq))
; Discriminator equation
;;; Fact-ids: Name FStar.Order.uu___is_Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,25-19,27); use=FStar.Order.fst(19,25-19,27)
  (forall ((@x0 Term))
   (! (= (FStar.Order.uu___is_Gt @x0) (BoxBool (is-FStar.Order.Gt @x0)))
    :pattern ((FStar.Order.uu___is_Gt @x0))
    :qid disc_equation_FStar.Order.Gt))
  :named disc_equation_FStar.Order.Gt))
; Discriminator equation
;;; Fact-ids: Name FStar.Order.uu___is_Lt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,15-19,17); use=FStar.Order.fst(19,15-19,17)
  (forall ((@x0 Term))
   (! (= (FStar.Order.uu___is_Lt @x0) (BoxBool (is-FStar.Order.Lt @x0)))
    :pattern ((FStar.Order.uu___is_Lt @x0))
    :qid disc_equation_FStar.Order.Lt))
  :named disc_equation_FStar.Order.Lt))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Cons @u0 @x1 @x2) (BoxBool (is-Prims.Cons @x2)))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid disc_equation_Prims.Cons))
  :named disc_equation_Prims.Cons))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Nil @u0 @x1 @x2) (BoxBool (is-Prims.Nil @x2)))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid disc_equation_Prims.Nil))
  :named disc_equation_Prims.Nil))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; equality for proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= FStar.Order.Eq@tok FStar.Order.Eq) :named equality_tok_FStar.Order.Eq@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= FStar.Order.Gt@tok FStar.Order.Gt) :named equality_tok_FStar.Order.Gt@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= FStar.Order.Lt@tok FStar.Order.Lt) :named equality_tok_FStar.Order.Lt@tok))
; Equation for FStar.Class.Ord.Raw.cmp
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(10,2-10,5); use=FStar.Class.Ord.Raw.fsti(10,2-10,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Ord.Raw.cmp @u0 @x1) (Tm_abs_096694d0e928cee2125a705192f338e2 @u0 @x1))
    :pattern ((FStar.Class.Ord.Raw.cmp @u0 @x1))
    :qid equation_FStar.Class.Ord.Raw.cmp))
  :named equation_FStar.Class.Ord.Raw.cmp))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
     ;; def=Prims.fst(466,49-466,65); use=Prims.fst(466,49-466,65)
     (and
      ;; def=Prims.fst(466,49-466,55); use=Prims.fst(466,49-466,55)
      (= @x1 @x2)
      ;; def=Prims.fst(466,59-466,65); use=Prims.fst(466,59-466,65)
      (= @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid equation_Prims.op_Equals_Equals_Equals))
  :named equation_Prims.op_Equals_Equals_Equals))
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
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Class.Eq.Raw.deq@tok @u0)))
    :pattern ((FStar.Class.Eq.Raw.deq@tok @u0))
    :qid fresh_token_FStar.Class.Eq.Raw.deq@tok))
  :named fresh_token_FStar.Class.Eq.Raw.deq@tok))
; fresh token
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! (forall ((@u0 Universe))
   (! (= 105 (Term_constr_id (FStar.Class.Ord.Raw.ord@tok @u0)))
    :pattern ((FStar.Class.Ord.Raw.ord@tok @u0))
    :qid fresh_token_FStar.Class.Ord.Raw.ord@tok))
  :named fresh_token_FStar.Class.Ord.Raw.ord@tok))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Class.Eq.Raw.deq @u2 @x3))
     (and
      (is-FStar.Class.Eq.Raw.Mkdeq @x1)
      (= @u2 (FStar.Class.Eq.Raw.Mkdeq_@0 @x1))
      (= @x3 (FStar.Class.Eq.Raw.Mkdeq_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Class.Eq.Raw.deq @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Class.Eq.Raw.deq))
  :named fuel_guarded_inversion_FStar.Class.Eq.Raw.deq))
; inversion axiom
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Class.Ord.Raw.ord @u2 @x3))
     (and
      (is-FStar.Class.Ord.Raw.Mkord @x1)
      (= @u2 (FStar.Class.Ord.Raw.Mkord_@0 @x1))
      (= @x3 (FStar.Class.Ord.Raw.Mkord_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Class.Ord.Raw.ord @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Class.Ord.Raw.ord))
  :named fuel_guarded_inversion_FStar.Class.Ord.Raw.ord))
; inversion axiom
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,5-19,10); use=FStar.Order.fst(19,5-19,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Order.order)
     (or (is-FStar.Order.Lt @x1) (is-FStar.Order.Eq @x1) (is-FStar.Order.Gt @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Order.order))
    :qid fuel_guarded_inversion_FStar.Order.order))
  :named fuel_guarded_inversion_FStar.Order.order))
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
; function token typing
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(10,2-10,5); use=FStar.Class.Ord.Raw.fsti(10,2-10,5)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Class.Ord.Raw.cmp@tok @u0) (Tm_arrow_f0df80e1c7baaa88f9734eb491e18f53 @u0))
    :pattern ((FStar.Class.Ord.Raw.cmp@tok @u0))
    :qid function_token_typing_FStar.Class.Ord.Raw.cmp))
  :named function_token_typing_FStar.Class.Ord.Raw.cmp))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
; interpretation_Tm_abs_096694d0e928cee2125a705192f338e2
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,0-11,1); use=FStar.Class.Ord.Raw.fsti(8,0-11,1)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_096694d0e928cee2125a705192f338e2 @u1 @x2) @x0)
     (FStar.Class.Ord.Raw.__proj__Mkord__item__cmp @u1 @x2 @x0))
    :pattern ((ApplyTT (Tm_abs_096694d0e928cee2125a705192f338e2 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_096694d0e928cee2125a705192f338e2))
  :named interpretation_Tm_abs_096694d0e928cee2125a705192f338e2))
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! (and
   ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Class.Eq.Raw.deq@tok @u0))
     :pattern ((FStar.Class.Eq.Raw.deq@tok @u0))
     :qid kinding_FStar.Class.Eq.Raw.deq@tok))
   ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Class.Eq.Raw.deq @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Class.Eq.Raw.deq @u0 @x1))
     :qid kinding_FStar.Class.Eq.Raw.deq@tok.1)))
  :named kinding_FStar.Class.Eq.Raw.deq@tok))
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! (and
   ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Class.Ord.Raw.ord@tok @u0))
     :pattern ((FStar.Class.Ord.Raw.ord@tok @u0))
     :qid kinding_FStar.Class.Ord.Raw.ord@tok))
   ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Class.Ord.Raw.ord @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Class.Ord.Raw.ord @u0 @x1))
     :qid kinding_FStar.Class.Ord.Raw.ord@tok.1)))
  :named kinding_FStar.Class.Ord.Raw.ord@tok))
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.order (Tm_type U_zero)) :named kinding_FStar.Order.order@tok))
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
; kinding_Tm_arrow_27cc418849843b85d0602c792e95b965
;;; Fact-ids: Name FStar.Order.compare_option; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(80,34-80,66); use=FStar.Order.fst(80,22-81,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_27cc418849843b85d0602c792e95b965 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_27cc418849843b85d0602c792e95b965 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_27cc418849843b85d0602c792e95b965))
  :named kinding_Tm_arrow_27cc418849843b85d0602c792e95b965))
; kinding_Tm_arrow_89658856f370356e96101c71b04a880c
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
  :named kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
; kinding_Tm_arrow_9b3451d3516d9a212e38d594e21576fc
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,11-10,23); use=FStar.Class.Ord.Raw.fsti(8,11-10,5)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_9b3451d3516d9a212e38d594e21576fc @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_9b3451d3516d9a212e38d594e21576fc @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_9b3451d3516d9a212e38d594e21576fc))
  :named kinding_Tm_arrow_9b3451d3516d9a212e38d594e21576fc))
; kinding_Tm_arrow_aca7228aed356ee1127b2dd8847c8667
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-10,23); use=FStar.Class.Ord.Raw.fsti(8,11-10,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_aca7228aed356ee1127b2dd8847c8667 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_aca7228aed356ee1127b2dd8847c8667 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_aca7228aed356ee1127b2dd8847c8667))
  :named kinding_Tm_arrow_aca7228aed356ee1127b2dd8847c8667))
; kinding_Tm_arrow_d7b55d75b2c1754734d0541303291905
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,11-10,23); use=FStar.Class.Ord.Raw.fsti(8,11-10,5)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d7b55d75b2c1754734d0541303291905 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d7b55d75b2c1754734d0541303291905 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d7b55d75b2c1754734d0541303291905))
  :named kinding_Tm_arrow_d7b55d75b2c1754734d0541303291905))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_arrow_f0df80e1c7baaa88f9734eb491e18f53
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-10,23); use=FStar.Class.Ord.Raw.fsti(8,11-10,5)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_f0df80e1c7baaa88f9734eb491e18f53 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_f0df80e1c7baaa88f9734eb491e18f53 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_f0df80e1c7baaa88f9734eb491e18f53))
  :named kinding_Tm_arrow_f0df80e1c7baaa88f9734eb491e18f53))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
;;; Fact-ids: Name FStar.Class.Ord.Raw.__proj__Mkord__item__cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(10,2-10,5); use=FStar.Class.Ord.Raw.fsti(10,2-10,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.Ord.Raw.__proj__Mkord__item__cmp @u0 @x1 @x2)
     (FStar.Class.Ord.Raw.Mkord_@cmp @x2))
    :pattern ((FStar.Class.Ord.Raw.__proj__Mkord__item__cmp @u0 @x1 @x2))
    :qid proj_equation_FStar.Class.Ord.Raw.Mkord_@cmp))
  :named proj_equation_FStar.Class.Ord.Raw.Mkord_@cmp))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Class.Eq.Raw.Mkdeq_@0 (FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2))
    :qid projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@0))
  :named projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Class.Eq.Raw.Mkdeq_@a (FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2))
    :qid projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@a))
  :named projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Class.Eq.Raw.Mkdeq_@eq (FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2))
    :qid projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@eq))
  :named projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Class.Ord.Raw.Mkord_@0 (FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3)) @u0)
    :pattern ((FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Class.Ord.Raw.Mkord_@0))
  :named projection_inverse_FStar.Class.Ord.Raw.Mkord_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Class.Ord.Raw.Mkord_@a (FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3)) @x1)
    :pattern ((FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Class.Ord.Raw.Mkord_@a))
  :named projection_inverse_FStar.Class.Ord.Raw.Mkord_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Class.Ord.Raw.Mkord_@cmp (FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3)) @x3)
    :pattern ((FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Class.Ord.Raw.Mkord_@cmp))
  :named projection_inverse_FStar.Class.Ord.Raw.Mkord_@cmp))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Class.Ord.Raw.Mkord_@super (FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3)) @x2)
    :pattern ((FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Class.Ord.Raw.Mkord_@super))
  :named projection_inverse_FStar.Class.Ord.Raw.Mkord_@super))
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
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3)
      (FStar.Class.Eq.Raw.deq @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3)
       (FStar.Class.Eq.Raw.deq @u1 @x4)))
    :qid subterm_ordering_FStar.Class.Eq.Raw.Mkdeq))
  :named subterm_ordering_FStar.Class.Eq.Raw.Mkdeq))
; subterm ordering
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4)
      (FStar.Class.Ord.Raw.ord @u1 @x5))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4)
       (FStar.Class.Ord.Raw.ord @u1 @x5)))
    :qid subterm_ordering_FStar.Class.Ord.Raw.Mkord))
  :named subterm_ordering_FStar.Class.Ord.Raw.Mkord))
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
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Class.Eq.Raw.deq@tok @u0) @x1) (FStar.Class.Eq.Raw.deq @u0 @x1))
    :pattern ((ApplyTT (FStar.Class.Eq.Raw.deq@tok @u0) @x1))
    :pattern ((FStar.Class.Eq.Raw.deq @u0 @x1))
    :qid token_correspondence_FStar.Class.Eq.Raw.deq@tok))
  :named token_correspondence_FStar.Class.Eq.Raw.deq@tok))
; Name-token correspondence
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(10,2-10,5); use=FStar.Class.Ord.Raw.fsti(10,2-10,5)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Class.Ord.Raw.fsti(10,2-10,5); use=FStar.Class.Ord.Raw.fsti(10,2-10,5)
    (forall ((@x1 Term))
     (! (= (ApplyTT (FStar.Class.Ord.Raw.cmp@tok @u0) @x1) (FStar.Class.Ord.Raw.cmp @u0 @x1))
      :pattern ((ApplyTT (FStar.Class.Ord.Raw.cmp@tok @u0) @x1))
      :pattern ((FStar.Class.Ord.Raw.cmp @u0 @x1))
      :qid token_correspondence_FStar.Class.Ord.Raw.cmp.1))
    :pattern ((FStar.Class.Ord.Raw.cmp@tok @u0))
    :qid token_correspondence_FStar.Class.Ord.Raw.cmp))
  :named token_correspondence_FStar.Class.Ord.Raw.cmp))
; name-token correspondence
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Class.Ord.Raw.ord@tok @u0) @x1) (FStar.Class.Ord.Raw.ord @u0 @x1))
    :pattern ((ApplyTT (FStar.Class.Ord.Raw.ord@tok @u0) @x1))
    :pattern ((FStar.Class.Ord.Raw.ord @u0 @x1))
    :qid token_correspondence_FStar.Class.Ord.Raw.ord@tok))
  :named token_correspondence_FStar.Class.Ord.Raw.ord@tok))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Class.Ord.Raw.__proj__Mkord__item__cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(10,2-10,5); use=FStar.Class.Ord.Raw.fsti(10,2-10,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Class.Ord.Raw.ord @u0 @x1)))
     (HasType
      (FStar.Class.Ord.Raw.__proj__Mkord__item__cmp @u0 @x1 @x2)
      (Tm_arrow_27cc418849843b85d0602c792e95b965 @x1 @u0)))
    :pattern ((FStar.Class.Ord.Raw.__proj__Mkord__item__cmp @u0 @x1 @x2))
    :qid typing_FStar.Class.Ord.Raw.__proj__Mkord__item__cmp))
  :named typing_FStar.Class.Ord.Raw.__proj__Mkord__item__cmp))
; free var typing
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(10,2-10,5); use=FStar.Class.Ord.Raw.fsti(10,2-10,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Class.Ord.Raw.cmp @u0 @x1) (Tm_arrow_aca7228aed356ee1127b2dd8847c8667 @u0 @x1)))
    :pattern ((FStar.Class.Ord.Raw.cmp @u0 @x1))
    :qid typing_FStar.Class.Ord.Raw.cmp))
  :named typing_FStar.Class.Ord.Raw.cmp))
; free var typing
;;; Fact-ids: Name FStar.Order.uu___is_Eq; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,20-19,22); use=FStar.Order.fst(19,20-19,22)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Order.order) (HasType (FStar.Order.uu___is_Eq @x0) Prims.bool))
    :pattern ((FStar.Order.uu___is_Eq @x0))
    :qid typing_FStar.Order.uu___is_Eq))
  :named typing_FStar.Order.uu___is_Eq))
; free var typing
;;; Fact-ids: Name FStar.Order.uu___is_Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,25-19,27); use=FStar.Order.fst(19,25-19,27)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Order.order) (HasType (FStar.Order.uu___is_Gt @x0) Prims.bool))
    :pattern ((FStar.Order.uu___is_Gt @x0))
    :qid typing_FStar.Order.uu___is_Gt))
  :named typing_FStar.Order.uu___is_Gt))
; free var typing
;;; Fact-ids: Name FStar.Order.uu___is_Lt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,15-19,17); use=FStar.Order.fst(19,15-19,17)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Order.order) (HasType (FStar.Order.uu___is_Lt @x0) Prims.bool))
    :pattern ((FStar.Order.uu___is_Lt @x0))
    :qid typing_FStar.Order.uu___is_Lt))
  :named typing_FStar.Order.uu___is_Lt))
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
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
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
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 @x1)
      (HasType @x4 @x2))
     (HasType (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid typing_Prims.op_Equals_Equals_Equals))
  :named typing_Prims.op_Equals_Equals_Equals))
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
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (Prims.uu___is_Cons @u0 @x1 @x2) Prims.bool))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid typing_Prims.uu___is_Cons))
  :named typing_Prims.uu___is_Cons))
; free var typing
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (Prims.uu___is_Nil @u0 @x1 @x2) Prims.bool))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid typing_Prims.uu___is_Nil))
  :named typing_Prims.uu___is_Nil))
; typing_Tm_abs_096694d0e928cee2125a705192f338e2
;;; Fact-ids: Name FStar.Class.Ord.Raw.cmp; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,0-11,1); use=FStar.Class.Ord.Raw.fsti(8,0-11,1)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_096694d0e928cee2125a705192f338e2 @u0 @x1)
     (Tm_arrow_aca7228aed356ee1127b2dd8847c8667 @u0 @x1))
    :pattern ((Tm_abs_096694d0e928cee2125a705192f338e2 @u0 @x1))
    :qid typing_Tm_abs_096694d0e928cee2125a705192f338e2))
  :named typing_Tm_abs_096694d0e928cee2125a705192f338e2))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.Eq@tok FStar.Order.order) :named typing_tok_FStar.Order.Eq@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.Gt@tok FStar.Order.order) :named typing_tok_FStar.Order.Gt@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.Lt@tok FStar.Order.order) :named typing_tok_FStar.Order.Lt@tok))
(push) ;; push{1
; universe local constant
(declare-fun uu___338 () Universe)
; a : Type (Type)
(declare-fun x_6f7451c0fb21db7945213d5a6ddc7ba7_1 () Term)
; binder_x_6f7451c0fb21db7945213d5a6ddc7ba7_1
;;; Fact-ids: 
(assert
 (! (HasType x_6f7451c0fb21db7945213d5a6ddc7ba7_1 (Tm_type uu___338))
  :named binder_x_6f7451c0fb21db7945213d5a6ddc7ba7_1))
; uu___1 : FStar.Class.Ord.Raw.ord a (FStar.Class.Ord.Raw.ord a)
(declare-fun x_bc7a295626b7bff99b10b4c943add34b_2 () Term)
; binder_x_bc7a295626b7bff99b10b4c943add34b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_bc7a295626b7bff99b10b4c943add34b_2
   (FStar.Class.Ord.Raw.ord uu___338 x_6f7451c0fb21db7945213d5a6ddc7ba7_1))
  :named binder_x_bc7a295626b7bff99b10b4c943add34b_2))
; x : a (a)
(declare-fun x_63f3a0ea10ec4ece67e36f01b0206203_3 () Term)
; binder_x_63f3a0ea10ec4ece67e36f01b0206203_3
;;; Fact-ids: 
(assert
 (! (HasType x_63f3a0ea10ec4ece67e36f01b0206203_3 x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
  :named binder_x_63f3a0ea10ec4ece67e36f01b0206203_3))
; xs : Prims.list a (Prims.list a)
(declare-fun x_4723844b3b4f344ba1ccb15a453c7e1e_4 () Term)
; binder_x_4723844b3b4f344ba1ccb15a453c7e1e_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_4723844b3b4f344ba1ccb15a453c7e1e_4
   (Prims.list uu___338 x_6f7451c0fb21db7945213d5a6ddc7ba7_1))
  :named binder_x_4723844b3b4f344ba1ccb15a453c7e1e_4))
(declare-fun Tm_refine_e101b9710bf9ac000237ffd058f5e212 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,26-48,35); use=FStar.Class.Ord.Raw.fst(41,26-48,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e101b9710bf9ac000237ffd058f5e212 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e101b9710bf9ac000237ffd058f5e212 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e101b9710bf9ac000237ffd058f5e212))
  :named refinement_kinding_Tm_refine_e101b9710bf9ac000237ffd058f5e212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,26-48,35); use=FStar.Class.Ord.Raw.fst(41,26-48,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e101b9710bf9ac000237ffd058f5e212 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.Class.Ord.Raw.fst(41,26-48,35); use=FStar.Class.Ord.Raw.fst(41,26-48,35)
      ;; def=FStar.Class.Ord.Raw.fst(41,26-48,35); use=FStar.Class.Ord.Raw.fst(41,26-48,35)
      (or
       ;; def=FStar.Class.Ord.Raw.fst(42,3-48,35); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
       (Valid
        ;; def=FStar.Class.Ord.Raw.fst(42,3-48,35); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
        (Prims.precedes
         @u2
         @u2
         (FStar.Class.Ord.Raw.ord @u2 @x3)
         (FStar.Class.Ord.Raw.ord @u2 x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
         @x4
         x_bc7a295626b7bff99b10b4c943add34b_2))
       ;; def=FStar.Class.Ord.Raw.fst(41,26-48,35); use=FStar.Class.Ord.Raw.fst(41,26-48,35)
       (and
        ;; def=FStar.Class.Ord.Raw.fst(41,26-41,32); use=FStar.Class.Ord.Raw.fst(41,26-41,32)
        (Valid
         ;; def=FStar.Class.Ord.Raw.fst(41,26-41,32); use=FStar.Class.Ord.Raw.fst(41,26-41,32)
         (Prims.op_Equals_Equals_Equals
          @u2
          (FStar.Class.Ord.Raw.ord @u2 @x3)
          (FStar.Class.Ord.Raw.ord @u2 x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
          @x4
          x_bc7a295626b7bff99b10b4c943add34b_2))
        ;; def=FStar.Class.Ord.Raw.fst(41,37-48,35); use=FStar.Class.Ord.Raw.fst(41,37-48,35)
        (or
         ;; def=FStar.Class.Ord.Raw.fst(42,3-48,35); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
         (Valid
          ;; def=FStar.Class.Ord.Raw.fst(42,3-48,35); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
          (Prims.precedes
           @u2
           @u2
           @x3
           x_6f7451c0fb21db7945213d5a6ddc7ba7_1
           @x5
           x_63f3a0ea10ec4ece67e36f01b0206203_3))
         ;; def=FStar.Class.Ord.Raw.fst(41,37-48,35); use=FStar.Class.Ord.Raw.fst(41,37-48,35)
         (and
          ;; def=FStar.Class.Ord.Raw.fst(41,37-41,38); use=FStar.Class.Ord.Raw.fst(41,37-41,38)
          (Valid
           ;; def=FStar.Class.Ord.Raw.fst(41,37-41,38); use=FStar.Class.Ord.Raw.fst(41,37-41,38)
           (Prims.op_Equals_Equals_Equals
            @u2
            @x3
            x_6f7451c0fb21db7945213d5a6ddc7ba7_1
            @x5
            x_63f3a0ea10ec4ece67e36f01b0206203_3))
          ;; def=FStar.Class.Ord.Raw.fst(42,3-48,35); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
          (Valid
           ;; def=FStar.Class.Ord.Raw.fst(42,3-48,35); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
           (Prims.precedes
            @u2
            @u2
            (Prims.list @u2 @x3)
            (Prims.list @u2 x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
            @x1
            x_4723844b3b4f344ba1ccb15a453c7e1e_4))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e101b9710bf9ac000237ffd058f5e212 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e101b9710bf9ac000237ffd058f5e212))
  :named refinement_interpretation_Tm_refine_e101b9710bf9ac000237ffd058f5e212))
; haseq for Tm_refine_e101b9710bf9ac000237ffd058f5e212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,26-48,35); use=FStar.Class.Ord.Raw.fst(41,26-48,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e101b9710bf9ac000237ffd058f5e212 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e101b9710bf9ac000237ffd058f5e212 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e101b9710bf9ac000237ffd058f5e212))
  :named haseqTm_refine_e101b9710bf9ac000237ffd058f5e212))
(declare-fun FStar.Class.Ord.Raw.insert_nodup (Universe Term Term Term Term) Term)

; {| _: ord a |} -> x: a -> xs: list a {_ << _ \/ _ === _ /\ (x << x \/ x === x /\ xs << xs)}   -> list a
(declare-fun Tm_arrow_772136fffa6c6dc9eb756e97f2914237 (Universe) Term)
; kinding_Tm_arrow_772136fffa6c6dc9eb756e97f2914237
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,22-48,35); use=FStar.Class.Ord.Raw.fst(41,22-48,35)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_772136fffa6c6dc9eb756e97f2914237 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_772136fffa6c6dc9eb756e97f2914237 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_772136fffa6c6dc9eb756e97f2914237))
  :named kinding_Tm_arrow_772136fffa6c6dc9eb756e97f2914237))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,22-48,35); use=FStar.Class.Ord.Raw.fst(41,22-48,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_772136fffa6c6dc9eb756e97f2914237 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_772136fffa6c6dc9eb756e97f2914237 @u2)))
    :qid FStar.Class.Ord.Raw_pre_typing_Tm_arrow_772136fffa6c6dc9eb756e97f2914237))
  :named FStar.Class.Ord.Raw_pre_typing_Tm_arrow_772136fffa6c6dc9eb756e97f2914237))
; interpretation_Tm_arrow_772136fffa6c6dc9eb756e97f2914237
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,22-48,35); use=FStar.Class.Ord.Raw.fst(41,22-48,35)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_772136fffa6c6dc9eb756e97f2914237 @u1))
     (and
      ;; def=FStar.Class.Ord.Raw.fst(41,22-48,35); use=FStar.Class.Ord.Raw.fst(41,22-48,35)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Class.Ord.Raw.ord @u1 @x2))
          (HasType @x4 @x2)
          (HasType @x5 (Tm_refine_e101b9710bf9ac000237ffd058f5e212 @u1 @x2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) (Prims.list @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_772136fffa6c6dc9eb756e97f2914237.1))
      (IsTotFun @x0)
      ;; def=FStar.Class.Ord.Raw.fst(41,22-48,35); use=FStar.Class.Ord.Raw.fst(41,22-48,35)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_772136fffa6c6dc9eb756e97f2914237.2))
      ;; def=FStar.Class.Ord.Raw.fst(41,22-48,35); use=FStar.Class.Ord.Raw.fst(41,22-48,35)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Class.Ord.Raw.ord @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_772136fffa6c6dc9eb756e97f2914237.3))
      ;; def=FStar.Class.Ord.Raw.fst(41,22-48,35); use=FStar.Class.Ord.Raw.fst(41,22-48,35)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Class.Ord.Raw.ord @u1 @x2))
          (HasType @x4 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_772136fffa6c6dc9eb756e97f2914237.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_772136fffa6c6dc9eb756e97f2914237 @u1)))
    :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_772136fffa6c6dc9eb756e97f2914237))
  :named FStar.Class.Ord.Raw_interpretation_Tm_arrow_772136fffa6c6dc9eb756e97f2914237))
(declare-fun FStar.Class.Ord.Raw.insert_nodup@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,8-41,20); use=FStar.Class.Ord.Raw.fst(41,8-41,20)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Class.Ord.Raw.fst(41,8-41,20); use=FStar.Class.Ord.Raw.fst(41,8-41,20)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.Class.Ord.Raw.insert_nodup@tok @u0) @x1) @x2) @x3)
        @x4)
       (FStar.Class.Ord.Raw.insert_nodup @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.Class.Ord.Raw.insert_nodup@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((FStar.Class.Ord.Raw.insert_nodup @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Class.Ord.Raw.insert_nodup.1))
    :pattern ((FStar.Class.Ord.Raw.insert_nodup@tok @u0))
    :qid token_correspondence_FStar.Class.Ord.Raw.insert_nodup))
  :named token_correspondence_FStar.Class.Ord.Raw.insert_nodup))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,8-41,20); use=FStar.Class.Ord.Raw.fst(41,8-41,20)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Class.Ord.Raw.insert_nodup@tok @u0)
     (Tm_arrow_772136fffa6c6dc9eb756e97f2914237 @u0))
    :pattern ((FStar.Class.Ord.Raw.insert_nodup@tok @u0))
    :qid function_token_typing_FStar.Class.Ord.Raw.insert_nodup))
  :named function_token_typing_FStar.Class.Ord.Raw.insert_nodup))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,8-41,20); use=FStar.Class.Ord.Raw.fst(41,8-41,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Class.Ord.Raw.ord @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_e101b9710bf9ac000237ffd058f5e212 @u0 @x1 @x2 @x3)))
     (HasType (FStar.Class.Ord.Raw.insert_nodup @u0 @x1 @x2 @x3 @x4) (Prims.list @u0 @x1)))
    :pattern ((FStar.Class.Ord.Raw.insert_nodup @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Class.Ord.Raw.insert_nodup))
  :named typing_FStar.Class.Ord.Raw.insert_nodup))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Ord.Raw.cmp @u0 @x1) (ApplyTT (FStar.Class.Ord.Raw.cmp@tok @u0) @x1))
    :pattern ((FStar.Class.Ord.Raw.cmp @u0 @x1))
    :qid @kick_partial_app_e1cfb8917972cce974b0a93bed68b9ea))
  :named @kick_partial_app_e1cfb8917972cce974b0a93bed68b9ea))





; Encoding query formula : forall (k: Prims.pure_post (Prims.list a)).
;   (forall (x: Prims.list a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;   (~(Nil? xs) ==>
;     (forall (b: a) (b: Prims.list a).
;         xs == b :: b ==>
;         (forall (k: Prims.pure_post (Prims.list a)).
;             (forall (x: Prims.list a). {:pattern Prims.guard_free (k x)} k x) ==>
;             (~(Eq? (FStar.Class.Ord.Raw.cmp x b)) /\ ~(Lt? (FStar.Class.Ord.Raw.cmp x b)) /\
;               ~(Gt? (FStar.Class.Ord.Raw.cmp x b)) ==>
;               Prims.l_False) /\
;             (~(Eq? (FStar.Class.Ord.Raw.cmp x b)) ==>
;               ~(Lt? (FStar.Class.Ord.Raw.cmp x b)) ==>
;               FStar.Class.Ord.Raw.cmp x b == FStar.Order.Gt ==> _ << _ \/ (x << x \/ b << xs)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec insert_nodup’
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
       (HasType
        @x0
        (Prims.pure_post uu___338 (Prims.list uu___338 x_6f7451c0fb21db7945213d5a6ddc7ba7_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
      (and
       (implies
        ;; def=FStar.Class.Ord.Raw.fst(41,43-41,45); use=FStar.Class.Ord.Raw.fst(42,9-42,11)
        (and
         ;; def=FStar.Class.Ord.Raw.fst(41,43-41,45); use=FStar.Class.Ord.Raw.fst(42,9-42,11)
         (not
          ;; def=FStar.Class.Ord.Raw.fst(41,43-41,45); use=FStar.Class.Ord.Raw.fst(42,9-42,11)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___338
            x_6f7451c0fb21db7945213d5a6ddc7ba7_1
            x_4723844b3b4f344ba1ccb15a453c7e1e_4)))
         ;; def=FStar.Class.Ord.Raw.fst(41,43-41,45); use=FStar.Class.Ord.Raw.fst(42,9-42,11)
         (not
          ;; def=FStar.Class.Ord.Raw.fst(41,43-41,45); use=FStar.Class.Ord.Raw.fst(42,9-42,11)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___338
            x_6f7451c0fb21db7945213d5a6ddc7ba7_1
            x_4723844b3b4f344ba1ccb15a453c7e1e_4))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
        (not
         ;; def=FStar.Class.Ord.Raw.fst(41,43-41,45); use=FStar.Class.Ord.Raw.fst(42,9-42,11)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___338
           x_6f7451c0fb21db7945213d5a6ddc7ba7_1
           x_4723844b3b4f344ba1ccb15a453c7e1e_4)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___338 x_6f7451c0fb21db7945213d5a6ddc7ba7_1))
               ;; def=FStar.Class.Ord.Raw.fst(41,43-44,10); use=FStar.Class.Ord.Raw.fst(42,9-44,10)
               (=
                x_4723844b3b4f344ba1ccb15a453c7e1e_4
                (Prims.Cons uu___338 x_6f7451c0fb21db7945213d5a6ddc7ba7_1 @x1 @x2)))
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Prims.pure_post
                    uu___338
                    (Prims.list uu___338 x_6f7451c0fb21db7945213d5a6ddc7ba7_1)))
                  ;; def=Prims.fst(368,29-368,90); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
                  (forall ((@x4 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
                     (ApplyTT @x3 @x4))
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.5)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
                 (and
                  (implies
                   ;; def=FStar.Class.Ord.Raw.fst(45,11-45,18); use=FStar.Class.Ord.Raw.fst(45,11-45,18)
                   (and
                    ;; def=FStar.Class.Ord.Raw.fst(45,11-45,18); use=FStar.Class.Ord.Raw.fst(45,11-45,18)
                    (not
                     ;; def=FStar.Class.Ord.Raw.fst(45,11-45,18); use=FStar.Class.Ord.Raw.fst(45,11-45,18)
                     (BoxBool_proj_0
                      (FStar.Order.uu___is_Eq
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Class.Ord.Raw.cmp@tok uu___338)
                           x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
                          x_bc7a295626b7bff99b10b4c943add34b_2)
                         x_63f3a0ea10ec4ece67e36f01b0206203_3)
                        @x1))))
                    ;; def=FStar.Class.Ord.Raw.fst(45,11-45,18); use=FStar.Class.Ord.Raw.fst(45,11-45,18)
                    (not
                     ;; def=FStar.Class.Ord.Raw.fst(45,11-45,18); use=FStar.Class.Ord.Raw.fst(45,11-45,18)
                     (BoxBool_proj_0
                      (FStar.Order.uu___is_Lt
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Class.Ord.Raw.cmp@tok uu___338)
                           x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
                          x_bc7a295626b7bff99b10b4c943add34b_2)
                         x_63f3a0ea10ec4ece67e36f01b0206203_3)
                        @x1))))
                    ;; def=FStar.Class.Ord.Raw.fst(45,11-45,18); use=FStar.Class.Ord.Raw.fst(45,11-45,18)
                    (not
                     ;; def=FStar.Class.Ord.Raw.fst(45,11-45,18); use=FStar.Class.Ord.Raw.fst(45,11-45,18)
                     (BoxBool_proj_0
                      (FStar.Order.uu___is_Gt
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Class.Ord.Raw.cmp@tok uu___338)
                           x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
                          x_bc7a295626b7bff99b10b4c943add34b_2)
                         x_63f3a0ea10ec4ece67e36f01b0206203_3)
                        @x1)))))
                   label_2)
                  (implies
                   ;; def=Prims.fst(355,18-355,39); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
                   (and
                    ;; def=Prims.fst(355,19-355,21); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
                    (not
                     ;; def=FStar.Class.Ord.Raw.fst(45,11-45,18); use=FStar.Class.Ord.Raw.fst(45,11-45,18)
                     (BoxBool_proj_0
                      (FStar.Order.uu___is_Eq
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Class.Ord.Raw.cmp@tok uu___338)
                           x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
                          x_bc7a295626b7bff99b10b4c943add34b_2)
                         x_63f3a0ea10ec4ece67e36f01b0206203_3)
                        @x1))))
                    ;; def=Prims.fst(355,19-355,21); use=FStar.Class.Ord.Raw.fst(42,3-48,35)
                    (not
                     ;; def=FStar.Class.Ord.Raw.fst(45,11-45,18); use=FStar.Class.Ord.Raw.fst(45,11-45,18)
                     (BoxBool_proj_0
                      (FStar.Order.uu___is_Lt
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Class.Ord.Raw.cmp@tok uu___338)
                           x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
                          x_bc7a295626b7bff99b10b4c943add34b_2)
                         x_63f3a0ea10ec4ece67e36f01b0206203_3)
                        @x1))))
                    ;; def=FStar.Class.Ord.Raw.fst(45,11-48,9); use=FStar.Class.Ord.Raw.fst(45,11-48,9)
                    (=
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Class.Ord.Raw.cmp@tok uu___338)
                         x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
                        x_bc7a295626b7bff99b10b4c943add34b_2)
                       x_63f3a0ea10ec4ece67e36f01b0206203_3)
                      @x1)
                     FStar.Order.Gt@tok))
                   ;; def=FStar.Class.Ord.Raw.fst(41,26-48,35); use=FStar.Class.Ord.Raw.fst(48,33-48,35)
                   (or
                    label_3
                    ;; def=FStar.Class.Ord.Raw.fst(42,3-48,35); use=FStar.Class.Ord.Raw.fst(48,33-48,35)
                    (Valid
                     ;; def=FStar.Class.Ord.Raw.fst(42,3-48,35); use=FStar.Class.Ord.Raw.fst(48,33-48,35)
                     (Prims.precedes
                      uu___338
                      uu___338
                      (FStar.Class.Ord.Raw.ord uu___338 x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
                      (FStar.Class.Ord.Raw.ord uu___338 x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
                      x_bc7a295626b7bff99b10b4c943add34b_2
                      x_bc7a295626b7bff99b10b4c943add34b_2))
                    ;; def=FStar.Class.Ord.Raw.fst(42,3-48,35); use=FStar.Class.Ord.Raw.fst(48,33-48,35)
                    (Valid
                     ;; def=FStar.Class.Ord.Raw.fst(42,3-48,35); use=FStar.Class.Ord.Raw.fst(48,33-48,35)
                     (Prims.precedes
                      uu___338
                      uu___338
                      x_6f7451c0fb21db7945213d5a6ddc7ba7_1
                      x_6f7451c0fb21db7945213d5a6ddc7ba7_1
                      x_63f3a0ea10ec4ece67e36f01b0206203_3
                      x_63f3a0ea10ec4ece67e36f01b0206203_3))
                    ;; def=FStar.Class.Ord.Raw.fst(42,3-48,35); use=FStar.Class.Ord.Raw.fst(48,33-48,35)
                    (Valid
                     ;; def=FStar.Class.Ord.Raw.fst(42,3-48,35); use=FStar.Class.Ord.Raw.fst(48,33-48,35)
                     (Prims.precedes
                      uu___338
                      uu___338
                      (Prims.list uu___338 x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
                      (Prims.list uu___338 x_6f7451c0fb21db7945213d5a6ddc7ba7_1)
                      @x2
                      x_4723844b3b4f344ba1ccb15a453c7e1e_4))))))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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

; QUERY ID: (FStar.Class.Ord.Raw.insert_nodup, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___196 () Universe)
; a : Type (Type)
(declare-fun x_cf03cefcc617eaf02840fd6bb9d62a0e_1 () Term)
; binder_x_cf03cefcc617eaf02840fd6bb9d62a0e_1
;;; Fact-ids: 
(assert
 (! (HasType x_cf03cefcc617eaf02840fd6bb9d62a0e_1 (Tm_type uu___196))
  :named binder_x_cf03cefcc617eaf02840fd6bb9d62a0e_1))
; uu___2 : FStar.Class.Ord.Raw.ord a (FStar.Class.Ord.Raw.ord a)
(declare-fun x_013b4a682d3d4a9db5d6445fa85703cc_2 () Term)
; binder_x_013b4a682d3d4a9db5d6445fa85703cc_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_013b4a682d3d4a9db5d6445fa85703cc_2
   (FStar.Class.Ord.Raw.ord uu___196 x_cf03cefcc617eaf02840fd6bb9d62a0e_1))
  :named binder_x_013b4a682d3d4a9db5d6445fa85703cc_2))
; xs : Prims.list a (Prims.list a)
(declare-fun x_a6dcdb6a09483eead1353b1a21396262_3 () Term)
; binder_x_a6dcdb6a09483eead1353b1a21396262_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_a6dcdb6a09483eead1353b1a21396262_3
   (Prims.list uu___196 x_cf03cefcc617eaf02840fd6bb9d62a0e_1))
  :named binder_x_a6dcdb6a09483eead1353b1a21396262_3))
(declare-fun Tm_refine_4d1677b982356d75444b64aee20defac (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,31-53,43); use=FStar.Class.Ord.Raw.fst(50,31-53,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4d1677b982356d75444b64aee20defac @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4d1677b982356d75444b64aee20defac @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4d1677b982356d75444b64aee20defac))
  :named refinement_kinding_Tm_refine_4d1677b982356d75444b64aee20defac))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,31-53,43); use=FStar.Class.Ord.Raw.fst(50,31-53,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4d1677b982356d75444b64aee20defac @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.Class.Ord.Raw.fst(50,31-53,43); use=FStar.Class.Ord.Raw.fst(50,31-53,43)
      ;; def=FStar.Class.Ord.Raw.fst(50,31-53,43); use=FStar.Class.Ord.Raw.fst(50,31-53,43)
      (or
       ;; def=FStar.Class.Ord.Raw.fst(51,2-53,43); use=FStar.Class.Ord.Raw.fst(51,2-53,43)
       (Valid
        ;; def=FStar.Class.Ord.Raw.fst(51,2-53,43); use=FStar.Class.Ord.Raw.fst(51,2-53,43)
        (Prims.precedes
         @u2
         @u2
         (FStar.Class.Ord.Raw.ord @u2 @x3)
         (FStar.Class.Ord.Raw.ord @u2 x_cf03cefcc617eaf02840fd6bb9d62a0e_1)
         @x4
         x_013b4a682d3d4a9db5d6445fa85703cc_2))
       ;; def=FStar.Class.Ord.Raw.fst(50,31-53,43); use=FStar.Class.Ord.Raw.fst(50,31-53,43)
       (and
        ;; def=FStar.Class.Ord.Raw.fst(50,31-50,37); use=FStar.Class.Ord.Raw.fst(50,31-50,37)
        (Valid
         ;; def=FStar.Class.Ord.Raw.fst(50,31-50,37); use=FStar.Class.Ord.Raw.fst(50,31-50,37)
         (Prims.op_Equals_Equals_Equals
          @u2
          (FStar.Class.Ord.Raw.ord @u2 @x3)
          (FStar.Class.Ord.Raw.ord @u2 x_cf03cefcc617eaf02840fd6bb9d62a0e_1)
          @x4
          x_013b4a682d3d4a9db5d6445fa85703cc_2))
        ;; def=FStar.Class.Ord.Raw.fst(51,2-53,43); use=FStar.Class.Ord.Raw.fst(51,2-53,43)
        (Valid
         ;; def=FStar.Class.Ord.Raw.fst(51,2-53,43); use=FStar.Class.Ord.Raw.fst(51,2-53,43)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 @x3)
          (Prims.list @u2 x_cf03cefcc617eaf02840fd6bb9d62a0e_1)
          @x1
          x_a6dcdb6a09483eead1353b1a21396262_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4d1677b982356d75444b64aee20defac @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4d1677b982356d75444b64aee20defac))
  :named refinement_interpretation_Tm_refine_4d1677b982356d75444b64aee20defac))
; haseq for Tm_refine_4d1677b982356d75444b64aee20defac
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,31-53,43); use=FStar.Class.Ord.Raw.fst(50,31-53,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4d1677b982356d75444b64aee20defac @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_4d1677b982356d75444b64aee20defac @u0 @x1 @x2))))
    :qid haseqTm_refine_4d1677b982356d75444b64aee20defac))
  :named haseqTm_refine_4d1677b982356d75444b64aee20defac))
(declare-fun FStar.Class.Ord.Raw.sort_dedup (Universe Term Term Term) Term)

; {| _: ord a |} -> xs: list a {_ << _ \/ _ === _ /\ xs << xs} -> list a
(declare-fun Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7 (Universe) Term)
; kinding_Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,31-53,43); use=FStar.Class.Ord.Raw.fst(50,8-53,43)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7))
  :named kinding_Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,31-53,43); use=FStar.Class.Ord.Raw.fst(50,8-53,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7 @u2)))
    :qid FStar.Class.Ord.Raw_pre_typing_Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7))
  :named FStar.Class.Ord.Raw_pre_typing_Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7))
; interpretation_Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,31-53,43); use=FStar.Class.Ord.Raw.fst(50,8-53,43)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7 @u1))
     (and
      ;; def=FStar.Class.Ord.Raw.fst(50,31-53,43); use=FStar.Class.Ord.Raw.fst(50,8-53,43)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Class.Ord.Raw.ord @u1 @x2))
          (HasType @x4 (Tm_refine_4d1677b982356d75444b64aee20defac @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) (Prims.list @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7.1))
      (IsTotFun @x0)
      ;; def=FStar.Class.Ord.Raw.fst(50,31-53,43); use=FStar.Class.Ord.Raw.fst(50,8-53,43)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7.2))
      ;; def=FStar.Class.Ord.Raw.fst(50,31-53,43); use=FStar.Class.Ord.Raw.fst(50,8-53,43)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Class.Ord.Raw.ord @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7 @u1)))
    :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7))
  :named FStar.Class.Ord.Raw_interpretation_Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7))
(declare-fun FStar.Class.Ord.Raw.sort_dedup@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,8-50,18); use=FStar.Class.Ord.Raw.fst(50,8-50,18)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Class.Ord.Raw.fst(50,8-50,18); use=FStar.Class.Ord.Raw.fst(50,8-50,18)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Class.Ord.Raw.sort_dedup@tok @u0) @x1) @x2) @x3)
       (FStar.Class.Ord.Raw.sort_dedup @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.Class.Ord.Raw.sort_dedup@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.Class.Ord.Raw.sort_dedup @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Class.Ord.Raw.sort_dedup.1))
    :pattern ((FStar.Class.Ord.Raw.sort_dedup@tok @u0))
    :qid token_correspondence_FStar.Class.Ord.Raw.sort_dedup))
  :named token_correspondence_FStar.Class.Ord.Raw.sort_dedup))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,8-50,18); use=FStar.Class.Ord.Raw.fst(50,8-50,18)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Class.Ord.Raw.sort_dedup@tok @u0)
     (Tm_arrow_bbb53fc0d9aee5eea620a4a17d038ec7 @u0))
    :pattern ((FStar.Class.Ord.Raw.sort_dedup@tok @u0))
    :qid function_token_typing_FStar.Class.Ord.Raw.sort_dedup))
  :named function_token_typing_FStar.Class.Ord.Raw.sort_dedup))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,8-50,18); use=FStar.Class.Ord.Raw.fst(50,8-50,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Class.Ord.Raw.ord @u0 @x1))
      (HasType @x3 (Tm_refine_4d1677b982356d75444b64aee20defac @u0 @x1 @x2)))
     (HasType (FStar.Class.Ord.Raw.sort_dedup @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.Class.Ord.Raw.sort_dedup @u0 @x1 @x2 @x3))
    :qid typing_FStar.Class.Ord.Raw.sort_dedup))
  :named typing_FStar.Class.Ord.Raw.sort_dedup))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list a)).
;   (forall (x: Prims.list a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;   (~(Nil? xs) ==> (forall (b: a) (b: Prims.list a). xs == b :: b ==> _ << _ \/ b << xs))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec sort_dedup’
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
       (HasType
        @x0
        (Prims.pure_post uu___196 (Prims.list uu___196 x_cf03cefcc617eaf02840fd6bb9d62a0e_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Class.Ord.Raw.fst(51,2-53,43)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(51,2-53,43)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(51,2-53,43)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Class.Ord.Raw.fst(51,2-53,43)
      (and
       (implies
        ;; def=FStar.Class.Ord.Raw.fst(50,41-50,43); use=FStar.Class.Ord.Raw.fst(51,8-51,10)
        (and
         ;; def=FStar.Class.Ord.Raw.fst(50,41-50,43); use=FStar.Class.Ord.Raw.fst(51,8-51,10)
         (not
          ;; def=FStar.Class.Ord.Raw.fst(50,41-50,43); use=FStar.Class.Ord.Raw.fst(51,8-51,10)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___196
            x_cf03cefcc617eaf02840fd6bb9d62a0e_1
            x_a6dcdb6a09483eead1353b1a21396262_3)))
         ;; def=FStar.Class.Ord.Raw.fst(50,41-50,43); use=FStar.Class.Ord.Raw.fst(51,8-51,10)
         (not
          ;; def=FStar.Class.Ord.Raw.fst(50,41-50,43); use=FStar.Class.Ord.Raw.fst(51,8-51,10)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___196
            x_cf03cefcc617eaf02840fd6bb9d62a0e_1
            x_a6dcdb6a09483eead1353b1a21396262_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.Class.Ord.Raw.fst(51,2-53,43)
        (not
         ;; def=FStar.Class.Ord.Raw.fst(50,41-50,43); use=FStar.Class.Ord.Raw.fst(51,8-51,10)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___196
           x_cf03cefcc617eaf02840fd6bb9d62a0e_1
           x_a6dcdb6a09483eead1353b1a21396262_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Ord.Raw.fst(51,2-53,43)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_cf03cefcc617eaf02840fd6bb9d62a0e_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Ord.Raw.fst(51,2-53,43)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___196 x_cf03cefcc617eaf02840fd6bb9d62a0e_1))
               ;; def=FStar.Class.Ord.Raw.fst(50,41-53,9); use=FStar.Class.Ord.Raw.fst(51,8-53,9)
               (=
                x_a6dcdb6a09483eead1353b1a21396262_3
                (Prims.Cons uu___196 x_cf03cefcc617eaf02840fd6bb9d62a0e_1 @x1 @x2)))
              ;; def=FStar.Class.Ord.Raw.fst(50,31-53,43); use=FStar.Class.Ord.Raw.fst(53,40-53,42)
              (or
               label_2
               ;; def=FStar.Class.Ord.Raw.fst(51,2-53,43); use=FStar.Class.Ord.Raw.fst(53,40-53,42)
               (Valid
                ;; def=FStar.Class.Ord.Raw.fst(51,2-53,43); use=FStar.Class.Ord.Raw.fst(53,40-53,42)
                (Prims.precedes
                 uu___196
                 uu___196
                 (FStar.Class.Ord.Raw.ord uu___196 x_cf03cefcc617eaf02840fd6bb9d62a0e_1)
                 (FStar.Class.Ord.Raw.ord uu___196 x_cf03cefcc617eaf02840fd6bb9d62a0e_1)
                 x_013b4a682d3d4a9db5d6445fa85703cc_2
                 x_013b4a682d3d4a9db5d6445fa85703cc_2))
               ;; def=FStar.Class.Ord.Raw.fst(51,2-53,43); use=FStar.Class.Ord.Raw.fst(53,40-53,42)
               (Valid
                ;; def=FStar.Class.Ord.Raw.fst(51,2-53,43); use=FStar.Class.Ord.Raw.fst(53,40-53,42)
                (Prims.precedes
                 uu___196
                 uu___196
                 (Prims.list uu___196 x_cf03cefcc617eaf02840fd6bb9d62a0e_1)
                 (Prims.list uu___196 x_cf03cefcc617eaf02840fd6bb9d62a0e_1)
                 @x2
                 x_a6dcdb6a09483eead1353b1a21396262_3))))
             :qid @query.3)))
          :qid @query.2)))))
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

; QUERY ID: (FStar.Class.Ord.Raw.sort_dedup, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Class.Ord.Raw.insert_nodup (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented
 (Fuel Universe Term Term Term Term)
 Term)
(declare-fun FStar.Class.Ord.Raw.sort_dedup (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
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
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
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
;;; Fact-ids: Name FStar.Class.Ord.Raw.insert_nodup; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,8-41,20); use=FStar.Class.Ord.Raw.fst(41,8-41,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Class.Ord.Raw.insert_nodup @u0 @x1 @x2 @x3 @x4)
     (FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.Class.Ord.Raw.insert_nodup @u0 @x1 @x2 @x3 @x4))
    :qid @fuel_correspondence_FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented))
  :named @fuel_correspondence_FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Class.Ord.Raw.sort_dedup; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,8-50,18); use=FStar.Class.Ord.Raw.fst(50,8-50,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Class.Ord.Raw.sort_dedup @u0 @x1 @x2 @x3)
     (FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.Class.Ord.Raw.sort_dedup @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented))
  :named @fuel_correspondence_FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.length @u0 @x1 @x2)
     (FStar.List.Tot.Base.length.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Class.Ord.Raw.insert_nodup; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,8-41,20); use=FStar.Class.Ord.Raw.fst(41,8-41,20)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
     (FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5))
    :pattern ((FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid @fuel_irrelevance_FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Class.Ord.Raw.sort_dedup; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,8-50,18); use=FStar.Class.Ord.Raw.fst(50,8-50,18)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Class.Ord.Raw.insert_nodup; Namespace FStar.Class.Ord.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Ord.Raw.cmp @u0 @x1) (ApplyTT (FStar.Class.Ord.Raw.cmp@tok @u0) @x1))
    :pattern ((FStar.Class.Ord.Raw.cmp @u0 @x1))
    :qid @kick_partial_app_a182db5f8affbfdbb7ece10b065f6825))
  :named @kick_partial_app_a182db5f8affbfdbb7ece10b065f6825))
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
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for fuel-instrumented recursive function: FStar.Class.Ord.Raw.insert_nodup
;;; Fact-ids: Name FStar.Class.Ord.Raw.insert_nodup; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,8-41,20); use=FStar.Class.Ord.Raw.fst(41,8-41,20)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Class.Ord.Raw.ord @u1 @x2))
      (HasType @x4 @x2)
      (HasType @x5 (Prims.list @u1 @x2)))
     (=
      (FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
      (let ((@lb6 @x5))
       (ite
        (is-Prims.Nil @lb6)
        (Prims.Cons @u1 @x2 @x4 (Prims.Nil @u1 @x2))
        (ite
         (is-Prims.Cons @lb6)
         (let
           ((@lb7
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.Class.Ord.Raw.cmp@tok @u1) @x2) @x3) @x4)
              (Prims.Cons_@hd @lb6))))
          (ite
           (is-FStar.Order.Eq @lb7)
           @x5
           (ite
            (is-FStar.Order.Lt @lb7)
            (Prims.Cons @u1 @x2 @x4 @x5)
            (ite
             (is-FStar.Order.Gt @lb7)
             (Prims.Cons
              @u1
              @x2
              (Prims.Cons_@hd @lb6)
              (FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented
               @u0
               @u1
               @x2
               @x3
               @x4
               (Prims.Cons_@tl @lb6)))
             Tm_unit))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid equation_with_fuel_FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented))
  :named equation_with_fuel_FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.Class.Ord.Raw.sort_dedup
;;; Fact-ids: Name FStar.Class.Ord.Raw.sort_dedup; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,8-50,18); use=FStar.Class.Ord.Raw.fst(50,8-50,18)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Class.Ord.Raw.ord @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        (Prims.Nil @u1 @x2)
        (ite
         (is-Prims.Cons @lb5)
         (FStar.Class.Ord.Raw.insert_nodup
          @u1
          @x2
          @x3
          (Prims.Cons_@hd @lb5)
          (FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented @u0 @u1 @x2 @x3 (Prims.Cons_@tl @lb5)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented))
  :named equation_with_fuel_FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.length
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxInt 0)
        (ite
         (is-Prims.Cons @lb4)
         (Prims.op_Addition
          (BoxInt 1)
          (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb4)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Class.Ord.Raw.insert_nodup; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,8-41,20); use=FStar.Class.Ord.Raw.fst(41,8-41,20)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Class.Ord.Raw.ord @u1 @x2))
      (HasType @x4 @x2)
      (HasType @x5 (Prims.list @u1 @x2)))
     (HasType
      (FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5)
      (Prims.list @u1 @x2)))
    :pattern ((FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5))
    :qid token_correspondence_FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented))
  :named token_correspondence_FStar.Class.Ord.Raw.insert_nodup.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Class.Ord.Raw.sort_dedup; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,8-50,18); use=FStar.Class.Ord.Raw.fst(50,8-50,18)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Class.Ord.Raw.ord @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (Prims.list @u1 @x2)))
    :pattern ((FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented))
  :named token_correspondence_FStar.Class.Ord.Raw.sort_dedup.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (HasType (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Class.Ord.Raw.insert_nodup; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(41,8-41,20); use=FStar.Class.Ord.Raw.fst(41,8-41,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Class.Ord.Raw.ord @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Prims.list @u0 @x1)))
     (HasType (FStar.Class.Ord.Raw.insert_nodup @u0 @x1 @x2 @x3 @x4) (Prims.list @u0 @x1)))
    :pattern ((FStar.Class.Ord.Raw.insert_nodup @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Class.Ord.Raw.insert_nodup))
  :named typing_FStar.Class.Ord.Raw.insert_nodup))
; free var typing
;;; Fact-ids: Name FStar.Class.Ord.Raw.sort_dedup; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(50,8-50,18); use=FStar.Class.Ord.Raw.fst(50,8-50,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Class.Ord.Raw.ord @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.Class.Ord.Raw.sort_dedup @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.Class.Ord.Raw.sort_dedup @u0 @x1 @x2 @x3))
    :qid typing_FStar.Class.Ord.Raw.sort_dedup))
  :named typing_FStar.Class.Ord.Raw.sort_dedup))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.length))
  :named typing_FStar.List.Tot.Base.length))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_52a35651939f73aaca5b4fa72f627c19 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(59,22-68,60); use=FStar.Class.Ord.Raw.fst(59,22-68,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_52a35651939f73aaca5b4fa72f627c19 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_52a35651939f73aaca5b4fa72f627c19 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_52a35651939f73aaca5b4fa72f627c19))
  :named refinement_kinding_Tm_refine_52a35651939f73aaca5b4fa72f627c19))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(59,22-68,60); use=FStar.Class.Ord.Raw.fst(59,22-68,60)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_52a35651939f73aaca5b4fa72f627c19 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.Class.Ord.Raw.fst(60,4-68,60); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
      ;; def=FStar.Class.Ord.Raw.fst(60,4-68,60); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
      (Valid
       ;; def=FStar.Class.Ord.Raw.fst(60,4-68,60); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
       (Prims.precedes
        U_zero
        U_zero
        Prims.int
        Prims.int
        (Prims.op_Addition
         (FStar.List.Tot.Base.length U_zero @x2 @x3)
         (FStar.List.Tot.Base.length U_zero @x2 @x1))
        (Prims.op_Addition
         (FStar.List.Tot.Base.length U_zero @x2 @x4)
         (FStar.List.Tot.Base.length U_zero @x2 @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_52a35651939f73aaca5b4fa72f627c19 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_52a35651939f73aaca5b4fa72f627c19))
  :named refinement_interpretation_Tm_refine_52a35651939f73aaca5b4fa72f627c19))
; haseq for Tm_refine_52a35651939f73aaca5b4fa72f627c19
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(59,22-68,60); use=FStar.Class.Ord.Raw.fst(59,22-68,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_52a35651939f73aaca5b4fa72f627c19 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_52a35651939f73aaca5b4fa72f627c19 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_52a35651939f73aaca5b4fa72f627c19))
  :named haseqTm_refine_52a35651939f73aaca5b4fa72f627c19))
; xd: list a ->     yd: list a ->     xs: list a ->     ys:       list a         { List.Tot.Base.length xs + List.Tot.Base.length ys <<           List.Tot.Base.length xs + List.Tot.Base.length ys }   -> Tot (list a & list a)
(declare-fun Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4 (Term Term Term) Term)
; kinding_Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(59,22-68,60); use=FStar.Class.Ord.Raw.fst(59,22-68,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4))
  :named kinding_Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(59,22-68,60); use=FStar.Class.Ord.Raw.fst(59,22-68,60)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4 @x2 @x3 @x4)))
    :qid FStar.Class.Ord.Raw_pre_typing_Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4))
  :named FStar.Class.Ord.Raw_pre_typing_Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4))
; interpretation_Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(59,22-68,60); use=FStar.Class.Ord.Raw.fst(59,22-68,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4 @x1 @x2 @x3))
     (and
      ;; def=FStar.Class.Ord.Raw.fst(59,22-68,60); use=FStar.Class.Ord.Raw.fst(59,22-68,60)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.list U_zero @x1))
          (HasType @x5 (Prims.list U_zero @x1))
          (HasType @x6 (Prims.list U_zero @x1))
          (HasType @x7 (Tm_refine_52a35651939f73aaca5b4fa72f627c19 @x1 @x6 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)
          (FStar.Pervasives.Native.tuple2
           U_zero
           U_zero
           (Prims.list U_zero @x1)
           (Prims.list U_zero @x1))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4.1))
      (IsTotFun @x0)
      ;; def=FStar.Class.Ord.Raw.fst(59,22-68,60); use=FStar.Class.Ord.Raw.fst(59,22-68,60)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Prims.list U_zero @x1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4.2))
      ;; def=FStar.Class.Ord.Raw.fst(59,22-68,60); use=FStar.Class.Ord.Raw.fst(59,22-68,60)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Prims.list U_zero @x1)) (HasType @x5 (Prims.list U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4.3))
      ;; def=FStar.Class.Ord.Raw.fst(59,22-68,60); use=FStar.Class.Ord.Raw.fst(59,22-68,60)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.list U_zero @x1))
          (HasType @x5 (Prims.list U_zero @x1))
          (HasType @x6 (Prims.list U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4 @x1 @x2 @x3)))
    :qid FStar.Class.Ord.Raw_interpretation_Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4))
  :named FStar.Class.Ord.Raw_interpretation_Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Ord.Raw.cmp @u0 @x1) (ApplyTT (FStar.Class.Ord.Raw.cmp@tok @u0) @x1))
    :pattern ((FStar.Class.Ord.Raw.cmp @u0 @x1))
    :qid @kick_partial_app_195c793dc60e044f7d0154684395bddf))
  :named @kick_partial_app_195c793dc60e044f7d0154684395bddf))







; Encoding query formula : forall (a: Type0) (_: FStar.Class.Ord.Raw.ord a) (xs: Prims.list a) (ys: Prims.list a).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.list a).
;     FStar.Class.Ord.Raw.sort_dedup xs == b ==>
;     (forall (b: Prims.list a).
;         FStar.Class.Ord.Raw.sort_dedup ys == b ==>
;         (forall (xd: Prims.list a)
;             (yd: Prims.list a)
;             (xs: Prims.list a)
;             (ys: Prims.list a)
;             (go:
;             (
;                   xd: Prims.list a ->
;                   yd: Prims.list a ->
;                   xs: Prims.list a ->
;                   ys:
;                     Prims.list a
;                       { FStar.List.Tot.Base.length xs + FStar.List.Tot.Base.length ys <<
;                         FStar.List.Tot.Base.length xs + FStar.List.Tot.Base.length ys }
;                 -> Prims.Tot (Prims.list a & Prims.list a))).
;             (* - Could not prove post-condition *)
;             forall (k: Prims.pure_post (Prims.list a & Prims.list a)).
;               (forall (x: Prims.list a & Prims.list a). {:pattern Prims.guard_free (k x)} k x) ==>
;               (forall (b: a) (b: Prims.list a) (b: a) (b: Prims.list a).
;                   (xs, ys) == (b :: b, b :: b) ==>
;                   (forall (k: Prims.pure_post (Prims.list a & Prims.list a)).
;                       (forall (x: Prims.list a & Prims.list a). {:pattern Prims.guard_free (k x)}
;                           k x) ==>
;                       (~(Lt? (FStar.Class.Ord.Raw.cmp b b)) /\ ~(Eq? (FStar.Class.Ord.Raw.cmp b b)) /\
;                         ~(Gt? (FStar.Class.Ord.Raw.cmp b b)) ==>
;                         Prims.l_False) /\
;                       (FStar.Class.Ord.Raw.cmp b b == FStar.Order.Lt ==>
;                         FStar.List.Tot.Base.length b + FStar.List.Tot.Base.length (b :: b) <<
;                         FStar.List.Tot.Base.length xs + FStar.List.Tot.Base.length ys) /\
;                       (~(Lt? (FStar.Class.Ord.Raw.cmp b b)) ==>
;                         (FStar.Class.Ord.Raw.cmp b b == FStar.Order.Eq ==>
;                           FStar.List.Tot.Base.length b + FStar.List.Tot.Base.length b <<
;                           FStar.List.Tot.Base.length xs + FStar.List.Tot.Base.length ys) /\
;                         (~(Eq? (FStar.Class.Ord.Raw.cmp b b)) ==>
;                           FStar.Class.Ord.Raw.cmp b b == FStar.Order.Gt ==>
;                           FStar.List.Tot.Base.length (b :: b) + FStar.List.Tot.Base.length b <<
;                           FStar.List.Tot.Base.length xs + FStar.List.Tot.Base.length ys))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ord_list_diff’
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
       (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
       (HasType @x2 (Prims.list U_zero @x0))
       (HasType @x3 (Prims.list U_zero @x0)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Ord.Raw.fst(56,2-70,16)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.list U_zero @x0))
          ;; def=FStar.Class.Ord.Raw.fst(57,6-57,27); use=FStar.Class.Ord.Raw.fst(57,6-57,27)
          (= (FStar.Class.Ord.Raw.sort_dedup U_zero @x0 @x1 @x2) @x4))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Ord.Raw.fst(56,2-70,16)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Prims.list U_zero @x0))
             ;; def=FStar.Class.Ord.Raw.fst(58,6-58,27); use=FStar.Class.Ord.Raw.fst(58,6-58,27)
             (= (FStar.Class.Ord.Raw.sort_dedup U_zero @x0 @x1 @x3) @x5))
            ;; def=FStar.Class.Ord.Raw.fst(58,30-70,16); use=FStar.Class.Ord.Raw.fst(58,30-70,16)
            (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
             (! (implies
               (and
                (HasType @x6 (Prims.list U_zero @x0))
                (HasType @x7 (Prims.list U_zero @x0))
                (HasType @x8 (Prims.list U_zero @x0))
                (HasType @x9 (Prims.list U_zero @x0))
                (HasType @x10 (Tm_arrow_5485f3d0127edcd64cedcc997cccd8e4 @x0 @x8 @x9)))
               ;; def=FStar.Class.Ord.Raw.fst(58,30-70,16); use=FStar.Class.Ord.Raw.fst(58,30-70,16)
               (forall ((@x11 Term))
                (! (implies
                  (and
                   (HasType
                    @x11
                    (Prims.pure_post
                     U_zero
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      U_zero
                      (Prims.list U_zero @x0)
                      (Prims.list U_zero @x0))))
                   ;; def=Prims.fst(368,29-368,90); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                   (forall ((@x12 Term))
                    (! ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                     (Valid
                      ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                      (ApplyTT @x11 @x12))
                     :pattern ((ApplyTT @x11 @x12))
                     :qid @query.5)))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                  (forall ((@x12 Term))
                   (! (implies
                     (HasType @x12 @x0)
                     ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                     (forall ((@x13 Term))
                      (! (implies
                        (HasType @x13 (Prims.list U_zero @x0))
                        ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                        (forall ((@x14 Term))
                         (! (implies
                           (HasType @x14 @x0)
                           ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                           (forall ((@x15 Term))
                            (! (implies
                              (and
                               (HasType @x15 (Prims.list U_zero @x0))
                               ;; def=FStar.Class.Ord.Raw.fst(60,10-61,18); use=FStar.Class.Ord.Raw.fst(60,10-61,18)
                               (=
                                (FStar.Pervasives.Native.Mktuple2
                                 U_zero
                                 U_zero
                                 (Prims.list U_zero @x0)
                                 (Prims.list U_zero @x0)
                                 @x8
                                 @x9)
                                (FStar.Pervasives.Native.Mktuple2
                                 U_zero
                                 U_zero
                                 (Prims.list U_zero @x0)
                                 (Prims.list U_zero @x0)
                                 (Prims.Cons U_zero @x0 @x12 @x13)
                                 (Prims.Cons U_zero @x0 @x14 @x15))))
                              ;; def=FStar.Class.Ord.Raw.fst(58,30-70,16); use=FStar.Class.Ord.Raw.fst(58,30-70,16)
                              (forall ((@x16 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x16
                                   (Prims.pure_post
                                    U_zero
                                    (FStar.Pervasives.Native.tuple2
                                     U_zero
                                     U_zero
                                     (Prims.list U_zero @x0)
                                     (Prims.list U_zero @x0))))
                                  ;; def=Prims.fst(368,29-368,90); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                                  (forall ((@x17 Term))
                                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                                    (Valid
                                     ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                                     (ApplyTT @x16 @x17))
                                    :pattern ((ApplyTT @x16 @x17))
                                    :qid @query.11)))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                                 (and
                                  (implies
                                   ;; def=FStar.Class.Ord.Raw.fst(62,12-62,19); use=FStar.Class.Ord.Raw.fst(62,12-62,19)
                                   (and
                                    ;; def=FStar.Class.Ord.Raw.fst(62,12-62,19); use=FStar.Class.Ord.Raw.fst(62,12-62,19)
                                    (not
                                     ;; def=FStar.Class.Ord.Raw.fst(62,12-62,19); use=FStar.Class.Ord.Raw.fst(62,12-62,19)
                                     (BoxBool_proj_0
                                      (FStar.Order.uu___is_Lt
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT (FStar.Class.Ord.Raw.cmp@tok U_zero) @x0)
                                          @x1)
                                         @x12)
                                        @x14))))
                                    ;; def=FStar.Class.Ord.Raw.fst(62,12-62,19); use=FStar.Class.Ord.Raw.fst(62,12-62,19)
                                    (not
                                     ;; def=FStar.Class.Ord.Raw.fst(62,12-62,19); use=FStar.Class.Ord.Raw.fst(62,12-62,19)
                                     (BoxBool_proj_0
                                      (FStar.Order.uu___is_Eq
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT (FStar.Class.Ord.Raw.cmp@tok U_zero) @x0)
                                          @x1)
                                         @x12)
                                        @x14))))
                                    ;; def=FStar.Class.Ord.Raw.fst(62,12-62,19); use=FStar.Class.Ord.Raw.fst(62,12-62,19)
                                    (not
                                     ;; def=FStar.Class.Ord.Raw.fst(62,12-62,19); use=FStar.Class.Ord.Raw.fst(62,12-62,19)
                                     (BoxBool_proj_0
                                      (FStar.Order.uu___is_Gt
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT (FStar.Class.Ord.Raw.cmp@tok U_zero) @x0)
                                          @x1)
                                         @x12)
                                        @x14)))))
                                   label_1)
                                  (implies
                                   ;; def=FStar.Class.Ord.Raw.fst(62,12-63,10); use=FStar.Class.Ord.Raw.fst(62,12-63,10)
                                   (=
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT (FStar.Class.Ord.Raw.cmp@tok U_zero) @x0)
                                       @x1)
                                      @x12)
                                     @x14)
                                    FStar.Order.Lt@tok)
                                   ;; def=FStar.Class.Ord.Raw.fst(60,4-68,60); use=FStar.Class.Ord.Raw.fst(63,41-63,48)
                                   (or
                                    label_2
                                    ;; def=FStar.Class.Ord.Raw.fst(60,4-68,60); use=FStar.Class.Ord.Raw.fst(63,41-63,48)
                                    (Valid
                                     ;; def=FStar.Class.Ord.Raw.fst(60,4-68,60); use=FStar.Class.Ord.Raw.fst(63,41-63,48)
                                     (Prims.precedes
                                      U_zero
                                      U_zero
                                      Prims.int
                                      Prims.int
                                      (Prims.op_Addition
                                       (FStar.List.Tot.Base.length U_zero @x0 @x13)
                                       (FStar.List.Tot.Base.length
                                        U_zero
                                        @x0
                                        (Prims.Cons U_zero @x0 @x14 @x15)))
                                      (Prims.op_Addition
                                       (FStar.List.Tot.Base.length U_zero @x0 @x8)
                                       (FStar.List.Tot.Base.length U_zero @x0 @x9))))))
                                  (implies
                                   ;; def=Prims.fst(355,19-355,21); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                                   (not
                                    ;; def=FStar.Class.Ord.Raw.fst(62,12-62,19); use=FStar.Class.Ord.Raw.fst(62,12-62,19)
                                    (BoxBool_proj_0
                                     (FStar.Order.uu___is_Lt
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT (FStar.Class.Ord.Raw.cmp@tok U_zero) @x0)
                                         @x1)
                                        @x12)
                                       @x14))))
                                   ;; def=Prims.fst(355,2-355,39); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                                   (and
                                    (implies
                                     ;; def=FStar.Class.Ord.Raw.fst(62,12-64,10); use=FStar.Class.Ord.Raw.fst(62,12-64,10)
                                     (=
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT (FStar.Class.Ord.Raw.cmp@tok U_zero) @x0)
                                         @x1)
                                        @x12)
                                       @x14)
                                      FStar.Order.Eq@tok)
                                     ;; def=FStar.Class.Ord.Raw.fst(60,4-68,60); use=FStar.Class.Ord.Raw.fst(64,41-64,43)
                                     (or
                                      label_3
                                      ;; def=FStar.Class.Ord.Raw.fst(60,4-68,60); use=FStar.Class.Ord.Raw.fst(64,41-64,43)
                                      (Valid
                                       ;; def=FStar.Class.Ord.Raw.fst(60,4-68,60); use=FStar.Class.Ord.Raw.fst(64,41-64,43)
                                       (Prims.precedes
                                        U_zero
                                        U_zero
                                        Prims.int
                                        Prims.int
                                        (Prims.op_Addition
                                         (FStar.List.Tot.Base.length U_zero @x0 @x13)
                                         (FStar.List.Tot.Base.length U_zero @x0 @x15))
                                        (Prims.op_Addition
                                         (FStar.List.Tot.Base.length U_zero @x0 @x8)
                                         (FStar.List.Tot.Base.length U_zero @x0 @x9))))))
                                    (implies
                                     ;; def=Prims.fst(355,18-355,39); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                                     (and
                                      ;; def=Prims.fst(355,19-355,21); use=FStar.Class.Ord.Raw.fst(60,4-68,60)
                                      (not
                                       ;; def=FStar.Class.Ord.Raw.fst(62,12-62,19); use=FStar.Class.Ord.Raw.fst(62,12-62,19)
                                       (BoxBool_proj_0
                                        (FStar.Order.uu___is_Eq
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT (FStar.Class.Ord.Raw.cmp@tok U_zero) @x0)
                                            @x1)
                                           @x12)
                                          @x14))))
                                      ;; def=FStar.Class.Ord.Raw.fst(62,12-65,10); use=FStar.Class.Ord.Raw.fst(62,12-65,10)
                                      (=
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT (FStar.Class.Ord.Raw.cmp@tok U_zero) @x0)
                                          @x1)
                                         @x12)
                                        @x14)
                                       FStar.Order.Gt@tok))
                                     ;; def=FStar.Class.Ord.Raw.fst(60,4-68,60); use=FStar.Class.Ord.Raw.fst(65,41-65,43)
                                     (or
                                      label_4
                                      ;; def=FStar.Class.Ord.Raw.fst(60,4-68,60); use=FStar.Class.Ord.Raw.fst(65,41-65,43)
                                      (Valid
                                       ;; def=FStar.Class.Ord.Raw.fst(60,4-68,60); use=FStar.Class.Ord.Raw.fst(65,41-65,43)
                                       (Prims.precedes
                                        U_zero
                                        U_zero
                                        Prims.int
                                        Prims.int
                                        (Prims.op_Addition
                                         (FStar.List.Tot.Base.length
                                          U_zero
                                          @x0
                                          (Prims.Cons U_zero @x0 @x12 @x13))
                                         (FStar.List.Tot.Base.length U_zero @x0 @x15))
                                        (Prims.op_Addition
                                         (FStar.List.Tot.Base.length U_zero @x0 @x8)
                                         (FStar.List.Tot.Base.length U_zero @x0 @x9))))))))))
                                :qid @query.10)))
                             :qid @query.9)))
                          :qid @query.8)))
                       :qid @query.7)))
                    :qid @query.6)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Class.Ord.Raw.ord_list_diff, 1)
; STATUS: unsat
