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
(declare-fun FStar.Class.Eq.Mkdeq (Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Class.Eq.Mkdeq_@0 (Term) Universe)
; Projector
(declare-fun FStar.Class.Eq.Mkdeq_@a (Term) Term)
; Projector
(declare-fun FStar.Class.Eq.Mkdeq_@eq_dec (Term) Term)
; Projector
(declare-fun FStar.Class.Eq.Mkdeq_@raw (Term) Term)
; Constructor
(declare-fun FStar.Class.Eq.Raw.Mkdeq (Universe Term Term) Term)
; Projector
(declare-fun FStar.Class.Eq.Raw.Mkdeq_@0 (Term) Universe)
; Projector
(declare-fun FStar.Class.Eq.Raw.Mkdeq_@a (Term) Term)
; Projector
(declare-fun FStar.Class.Eq.Raw.Mkdeq_@eq (Term) Term)
(declare-fun FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq (Universe Term Term) Term)
(declare-fun FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok (Universe) Term)
; Constructor
(declare-fun FStar.Class.Eq.Raw.deq (Universe Term) Term)
; token
(declare-fun FStar.Class.Eq.Raw.deq@tok (Universe) Term)
(declare-fun FStar.Class.Eq.Raw.eqList (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Class.Eq.Raw.eqList.fuel_instrumented (Fuel Universe Term Term Term Term) Term)
(declare-fun FStar.Class.Eq.Raw.eqList@tok (Universe) Term)
(declare-fun FStar.Class.Eq.__proj__Mkdeq__item__raw (Universe Term Term) Term)
(declare-fun FStar.Class.Eq.decides_eq (Universe Term Term) Term)
; Constructor
(declare-fun FStar.Class.Eq.deq (Universe Term) Term)
; token
(declare-fun FStar.Class.Eq.deq@tok (Universe) Term)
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
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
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
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 (Term Universe Term) Term)
(declare-fun Tm_abs_b0301ce656b196b9246e1ad588d670eb (Term Universe Term Term) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_89658856f370356e96101c71b04a880c (Term Universe) Term)
; projectee: deq a -> _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a (Universe) Term)
; eq: (_: a -> _: a -> Prims.bool) -> xs: Prims.list a -> ys: Prims.list a -> Prims.bool
(declare-fun Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4 (Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Class.Eq.Mkdeq ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 123)
  (=
   __@x0
   (FStar.Class.Eq.Mkdeq
    (FStar.Class.Eq.Mkdeq_@0 __@x0)
    (FStar.Class.Eq.Mkdeq_@a __@x0)
    (FStar.Class.Eq.Mkdeq_@raw __@x0)
    (FStar.Class.Eq.Mkdeq_@eq_dec __@x0)))))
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Class.Eq.Raw.eqList; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(34,8-34,14); use=FStar.Class.Eq.Raw.fst(34,8-34,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Class.Eq.Raw.eqList @u0 @x1 @x2 @x3 @x4)
     (FStar.Class.Eq.Raw.eqList.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.Class.Eq.Raw.eqList @u0 @x1 @x2 @x3 @x4))
    :qid @fuel_correspondence_FStar.Class.Eq.Raw.eqList.fuel_instrumented))
  :named @fuel_correspondence_FStar.Class.Eq.Raw.eqList.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Class.Eq.Raw.eqList; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(34,8-34,14); use=FStar.Class.Eq.Raw.fst(34,8-34,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Class.Eq.Raw.eqList.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
     (FStar.Class.Eq.Raw.eqList.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5))
    :pattern ((FStar.Class.Eq.Raw.eqList.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid @fuel_irrelevance_FStar.Class.Eq.Raw.eqList.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Class.Eq.Raw.eqList.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Class.Eq.eq; Namespace FStar.Class.Eq
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_0591ada2b709942de35a35ba76b2f202))
  :named @kick_partial_app_0591ada2b709942de35a35ba76b2f202))
; kick_partial_app
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_list; Namespace FStar.Class.Eq.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Class.Eq.Raw.eqList @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.eqList@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((FStar.Class.Eq.Raw.eqList @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_ac1273135ab6e27c0c29e018240e148d))
  :named @kick_partial_app_ac1273135ab6e27c0c29e018240e148d))
; interpretation_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a
;;; Fact-ids: Name FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,6-19,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a @u1))
     (and
      ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,6-19,21)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Class.Eq.Raw.deq @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a.1))
      (IsTotFun @x0)
      ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,6-19,21)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a @u1)))
    :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a))
  :named FStar.Class.Eq.Raw_interpretation_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a))
; interpretation_Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4
;;; Fact-ids: Name FStar.Class.Eq.Raw.eqList; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(34,16-34,67); use=FStar.Class.Eq.Raw.fst(34,16-34,67)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4 @u1))
     (and
      ;; def=FStar.Class.Eq.Raw.fst(34,16-34,67); use=FStar.Class.Eq.Raw.fst(34,16-34,67)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1))
          (HasType @x4 (Prims.list @u1 @x2))
          (HasType @x5 (Prims.list @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4.1))
      (IsTotFun @x0)
      ;; def=FStar.Class.Eq.Raw.fst(34,16-34,67); use=FStar.Class.Eq.Raw.fst(34,16-34,67)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4.2))
      ;; def=FStar.Class.Eq.Raw.fst(34,16-34,67); use=FStar.Class.Eq.Raw.fst(34,16-34,67)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4.3))
      ;; def=FStar.Class.Eq.Raw.fst(34,16-34,67); use=FStar.Class.Eq.Raw.fst(34,16-34,67)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1))
          (HasType @x4 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4 @u1)))
    :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4))
  :named FStar.Class.Eq.Raw_interpretation_Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4))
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
;;; Fact-ids: Name FStar.Class.Eq.deq; Namespace FStar.Class.Eq; Name FStar.Class.Eq.Mkdeq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(24,6-24,9); use=FStar.Class.Eq.fst(24,6-24,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 123 (Term_constr_id (FStar.Class.Eq.Mkdeq @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Class.Eq.Mkdeq @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.Class.Eq.Mkdeq))
  :named constructor_distinct_FStar.Class.Eq.Mkdeq))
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
;;; Fact-ids: Name FStar.Class.Eq.deq; Namespace FStar.Class.Eq; Name FStar.Class.Eq.Mkdeq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(24,6-24,9); use=FStar.Class.Eq.fst(24,6-24,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 116 (Term_constr_id (FStar.Class.Eq.deq @u0 @x1)))
    :pattern ((FStar.Class.Eq.deq @u0 @x1))
    :qid constructor_distinct_FStar.Class.Eq.deq))
  :named constructor_distinct_FStar.Class.Eq.deq))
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
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Class.Eq.deq; Namespace FStar.Class.Eq; Name FStar.Class.Eq.Mkdeq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(24,6-24,9); use=FStar.Class.Eq.fst(24,6-24,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Class.Eq.Mkdeq @u1 @x2 @x3 @x4) (FStar.Class.Eq.deq @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Class.Eq.Raw.deq @u1 @x5))
      (HasTypeFuel
       @u0
       @x4
       (Prims.squash
        (FStar.Class.Eq.decides_eq @u1 @x5 (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u1 @x5 @x3))))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Class.Eq.Mkdeq @u1 @x2 @x3 @x4) (FStar.Class.Eq.deq @u1 @x5)))
    :qid data_elim_FStar.Class.Eq.Mkdeq))
  :named data_elim_FStar.Class.Eq.Mkdeq))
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
;;; Fact-ids: Name FStar.Class.Eq.deq; Namespace FStar.Class.Eq; Name FStar.Class.Eq.Mkdeq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(24,6-24,9); use=FStar.Class.Eq.fst(24,6-24,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Class.Eq.Raw.deq @u1 @x2))
      (HasTypeFuel
       @u0
       @x4
       (Prims.squash
        (FStar.Class.Eq.decides_eq @u1 @x2 (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u1 @x2 @x3)))))
     (HasTypeFuel @u0 (FStar.Class.Eq.Mkdeq @u1 @x2 @x3 @x4) (FStar.Class.Eq.deq @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.Class.Eq.Mkdeq @u1 @x2 @x3 @x4) (FStar.Class.Eq.deq @u1 @x2)))
    :qid data_typing_intro_FStar.Class.Eq.Mkdeq@tok))
  :named data_typing_intro_FStar.Class.Eq.Mkdeq@tok))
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
; Equation for FStar.Class.Eq.decides_eq
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(21,4-21,14); use=FStar.Class.Eq.fst(21,4-21,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.Eq.decides_eq @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x1 @u0 @x2)))
    :pattern ((FStar.Class.Eq.decides_eq @u0 @x1 @x2))
    :qid defn_equation_FStar.Class.Eq.decides_eq))
  :named defn_equation_FStar.Class.Eq.decides_eq))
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
; Equation for FStar.Class.Eq.decides_eq
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(21,4-21,14); use=FStar.Class.Eq.fst(21,4-21,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Class.Eq.decides_eq @u0 @x1 @x2))
     ;; def=FStar.Class.Eq.fst(22,2-22,31); use=FStar.Class.Eq.fst(22,2-22,31)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=FStar.Class.Eq.fst(22,14-22,31); use=FStar.Class.Eq.fst(22,14-22,31)
        (iff
         ;; def=FStar.Class.Eq.fst(22,14-22,19); use=FStar.Class.Eq.fst(22,14-22,19)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.Class.Eq.fst(22,25-22,31); use=FStar.Class.Eq.fst(22,25-22,31)
         (= @x3 @x4)))
       :qid equation_FStar.Class.Eq.decides_eq.1)))
    :pattern ((FStar.Class.Eq.decides_eq @u0 @x1 @x2))
    :qid equation_FStar.Class.Eq.decides_eq))
  :named equation_FStar.Class.Eq.decides_eq))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.l_iff
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.l_iff @x0 @x1) (Prims.l_and (Prims.l_imp @x0 @x1) (Prims.l_imp @x1 @x0)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid equation_Prims.l_iff))
  :named equation_Prims.l_iff))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for fuel-instrumented recursive function: FStar.Class.Eq.Raw.eqList
;;; Fact-ids: Name FStar.Class.Eq.Raw.eqList; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(34,8-34,14); use=FStar.Class.Eq.Raw.fst(34,8-34,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2))
      (HasType @x5 (Prims.list @u1 @x2)))
     (=
      (FStar.Class.Eq.Raw.eqList.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
      (let
        ((@lb6
          (FStar.Pervasives.Native.Mktuple2
           @u1
           @u1
           (Prims.list @u1 @x2)
           (Prims.list @u1 @x2)
           @x4
           @x5)))
       (ite
        (and
         (is-Prims.Nil (FStar.Pervasives.Native.Mktuple2_@_1 @lb6))
         (is-Prims.Nil (FStar.Pervasives.Native.Mktuple2_@_2 @lb6)))
        (BoxBool true)
        (ite
         (and
          (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_1 @lb6))
          (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_2 @lb6)))
         (Prims.op_AmpAmp
          (ApplyTT
           (ApplyTT @x3 (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_1 @lb6)))
           (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb6)))
          (FStar.Class.Eq.Raw.eqList.fuel_instrumented
           @u0
           @u1
           @x2
           @x3
           (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_1 @lb6))
           (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb6))))
         (BoxBool false))))))
    :weight 0
    :pattern ((FStar.Class.Eq.Raw.eqList.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid equation_with_fuel_FStar.Class.Eq.Raw.eqList.fuel_instrumented))
  :named equation_with_fuel_FStar.Class.Eq.Raw.eqList.fuel_instrumented))
; fresh token
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Class.Eq.Raw.deq@tok @u0)))
    :pattern ((FStar.Class.Eq.Raw.deq@tok @u0))
    :qid fresh_token_FStar.Class.Eq.Raw.deq@tok))
  :named fresh_token_FStar.Class.Eq.Raw.deq@tok))
; fresh token
;;; Fact-ids: Name FStar.Class.Eq.deq; Namespace FStar.Class.Eq; Name FStar.Class.Eq.Mkdeq; Namespace FStar.Class.Eq
(assert
 (! (forall ((@u0 Universe))
   (! (= 117 (Term_constr_id (FStar.Class.Eq.deq@tok @u0)))
    :pattern ((FStar.Class.Eq.deq@tok @u0))
    :qid fresh_token_FStar.Class.Eq.deq@tok))
  :named fresh_token_FStar.Class.Eq.deq@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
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
;;; Fact-ids: Name FStar.Class.Eq.deq; Namespace FStar.Class.Eq; Name FStar.Class.Eq.Mkdeq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(24,6-24,9); use=FStar.Class.Eq.fst(24,6-24,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Class.Eq.deq @u2 @x3))
     (and
      (is-FStar.Class.Eq.Mkdeq @x1)
      (= @u2 (FStar.Class.Eq.Mkdeq_@0 @x1))
      (= @x3 (FStar.Class.Eq.Mkdeq_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Class.Eq.deq @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Class.Eq.deq))
  :named fuel_guarded_inversion_FStar.Class.Eq.deq))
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
;;; Fact-ids: Name FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok @u0)
     (Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a @u0))
    :pattern ((FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok @u0))
    :qid function_token_typing_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq))
  :named function_token_typing_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq))
; function token typing
;;; Fact-ids: Name FStar.Class.Eq.Raw.eqList; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(34,8-34,14); use=FStar.Class.Eq.Raw.fst(34,8-34,14)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Class.Eq.Raw.eqList@tok @u0) (Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4 @u0))
    :pattern ((FStar.Class.Eq.Raw.eqList@tok @u0))
    :qid function_token_typing_FStar.Class.Eq.Raw.eqList))
  :named function_token_typing_FStar.Class.Eq.Raw.eqList))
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
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
; interpretation_Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(22,11-22,31); use=FStar.Class.Eq.fst(22,11-22,31)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_b0301ce656b196b9246e1ad588d670eb @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68))
  :named interpretation_Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68))
; interpretation_Tm_abs_b0301ce656b196b9246e1ad588d670eb
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(22,11-22,31); use=FStar.Class.Eq.fst(22,11-22,31)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_b0301ce656b196b9246e1ad588d670eb @x1 @u2 @x3 @x4) @x0)
     (Prims.l_iff (Prims.b2t (ApplyTT (ApplyTT @x3 @x4) @x0)) (Prims.eq2 @u2 @x1 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_b0301ce656b196b9246e1ad588d670eb @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_b0301ce656b196b9246e1ad588d670eb))
  :named interpretation_Tm_abs_b0301ce656b196b9246e1ad588d670eb))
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
;;; Fact-ids: Name FStar.Class.Eq.deq; Namespace FStar.Class.Eq; Name FStar.Class.Eq.Mkdeq; Namespace FStar.Class.Eq
(assert
 (! (and
   ;; def=FStar.Class.Eq.fst(24,6-24,9); use=FStar.Class.Eq.fst(24,6-24,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Class.Eq.deq@tok @u0))
     :pattern ((FStar.Class.Eq.deq@tok @u0))
     :qid kinding_FStar.Class.Eq.deq@tok))
   ;; def=FStar.Class.Eq.fst(24,6-24,9); use=FStar.Class.Eq.fst(24,6-24,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Class.Eq.deq @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Class.Eq.deq @u0 @x1))
     :qid kinding_FStar.Class.Eq.deq@tok.1)))
  :named kinding_FStar.Class.Eq.deq@tok))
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
; kinding_Tm_arrow_89658856f370356e96101c71b04a880c
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
  :named kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
; kinding_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a
;;; Fact-ids: Name FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,6-19,21)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a))
  :named kinding_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a))
; kinding_Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4
;;; Fact-ids: Name FStar.Class.Eq.Raw.eqList; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(34,16-34,67); use=FStar.Class.Eq.Raw.fst(34,16-34,67)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4))
  :named kinding_Tm_arrow_d3ff3e808ba82494b0ba26986e3f84e4))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; <==> interpretation
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (iff (Valid @x0) (Valid @x1)) (Valid (Prims.l_iff @x0 @x1)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid l_iff-interp))
  :named l_iff-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(22,2-22,31); use=FStar.Class.Eq.fst(22,2-22,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x1 @u0 @x2)))
     ;; def=FStar.Class.Eq.fst(22,2-22,31); use=FStar.Class.Eq.fst(22,2-22,31)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=FStar.Class.Eq.fst(22,14-22,31); use=FStar.Class.Eq.fst(22,14-22,31)
        (iff
         ;; def=FStar.Class.Eq.fst(22,14-22,19); use=FStar.Class.Eq.fst(22,14-22,19)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.Class.Eq.fst(22,25-22,31); use=FStar.Class.Eq.fst(22,25-22,31)
         (= @x3 @x4)))
       :qid l_quant_interp_24aaef63d57a138f3f5661d0f03f8ed6.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x1 @u0 @x2))))
    :qid l_quant_interp_24aaef63d57a138f3f5661d0f03f8ed6))
  :named l_quant_interp_24aaef63d57a138f3f5661d0f03f8ed6))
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
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
; Projector equation
;;; Fact-ids: Name FStar.Class.Eq.__proj__Mkdeq__item__raw; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(25,2-25,5); use=FStar.Class.Eq.fst(25,2-25,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Class.Eq.__proj__Mkdeq__item__raw @u0 @x1 @x2) (FStar.Class.Eq.Mkdeq_@raw @x2))
    :pattern ((FStar.Class.Eq.__proj__Mkdeq__item__raw @u0 @x1 @x2))
    :qid proj_equation_FStar.Class.Eq.Mkdeq_@raw))
  :named proj_equation_FStar.Class.Eq.Mkdeq_@raw))
; Projector equation
;;; Fact-ids: Name FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2) (FStar.Class.Eq.Raw.Mkdeq_@eq @x2))
    :pattern ((FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2))
    :qid proj_equation_FStar.Class.Eq.Raw.Mkdeq_@eq))
  :named proj_equation_FStar.Class.Eq.Raw.Mkdeq_@eq))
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
;;; Fact-ids: Name FStar.Class.Eq.deq; Namespace FStar.Class.Eq; Name FStar.Class.Eq.Mkdeq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(24,6-24,9); use=FStar.Class.Eq.fst(24,6-24,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Class.Eq.Mkdeq_@0 (FStar.Class.Eq.Mkdeq @u0 @x1 @x2 @x3)) @u0)
    :pattern ((FStar.Class.Eq.Mkdeq @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Class.Eq.Mkdeq_@0))
  :named projection_inverse_FStar.Class.Eq.Mkdeq_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Eq.deq; Namespace FStar.Class.Eq; Name FStar.Class.Eq.Mkdeq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(24,6-24,9); use=FStar.Class.Eq.fst(24,6-24,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Class.Eq.Mkdeq_@a (FStar.Class.Eq.Mkdeq @u0 @x1 @x2 @x3)) @x1)
    :pattern ((FStar.Class.Eq.Mkdeq @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Class.Eq.Mkdeq_@a))
  :named projection_inverse_FStar.Class.Eq.Mkdeq_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Eq.deq; Namespace FStar.Class.Eq; Name FStar.Class.Eq.Mkdeq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(24,6-24,9); use=FStar.Class.Eq.fst(24,6-24,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Class.Eq.Mkdeq_@eq_dec (FStar.Class.Eq.Mkdeq @u0 @x1 @x2 @x3)) @x3)
    :pattern ((FStar.Class.Eq.Mkdeq @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Class.Eq.Mkdeq_@eq_dec))
  :named projection_inverse_FStar.Class.Eq.Mkdeq_@eq_dec))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Eq.deq; Namespace FStar.Class.Eq; Name FStar.Class.Eq.Mkdeq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(24,6-24,9); use=FStar.Class.Eq.fst(24,6-24,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Class.Eq.Mkdeq_@raw (FStar.Class.Eq.Mkdeq @u0 @x1 @x2 @x3)) @x2)
    :pattern ((FStar.Class.Eq.Mkdeq @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Class.Eq.Mkdeq_@raw))
  :named projection_inverse_FStar.Class.Eq.Mkdeq_@raw))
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
;;; Fact-ids: Name FStar.Class.Eq.deq; Namespace FStar.Class.Eq; Name FStar.Class.Eq.Mkdeq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(24,6-24,9); use=FStar.Class.Eq.fst(24,6-24,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Class.Eq.Mkdeq @u1 @x2 @x3 @x4) (FStar.Class.Eq.deq @u1 @x5))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Class.Eq.Mkdeq @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Class.Eq.Mkdeq @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Class.Eq.Mkdeq @u1 @x2 @x3 @x4) (FStar.Class.Eq.deq @u1 @x5)))
    :qid subterm_ordering_FStar.Class.Eq.Mkdeq))
  :named subterm_ordering_FStar.Class.Eq.Mkdeq))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok @u0) @x1) @x2)
       (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok @u0) @x1) @x2))
      :pattern ((FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2))
      :qid token_correspondence_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq.1))
    :pattern ((FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok @u0))
    :qid token_correspondence_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq))
  :named token_correspondence_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq))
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
;;; Fact-ids: Name FStar.Class.Eq.Raw.eqList; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(34,8-34,14); use=FStar.Class.Eq.Raw.fst(34,8-34,14)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Class.Eq.Raw.fst(34,8-34,14); use=FStar.Class.Eq.Raw.fst(34,8-34,14)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.eqList@tok @u0) @x1) @x2) @x3) @x4)
       (FStar.Class.Eq.Raw.eqList @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.eqList@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((FStar.Class.Eq.Raw.eqList @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Class.Eq.Raw.eqList.1))
    :pattern ((FStar.Class.Eq.Raw.eqList@tok @u0))
    :qid token_correspondence_FStar.Class.Eq.Raw.eqList))
  :named token_correspondence_FStar.Class.Eq.Raw.eqList))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Class.Eq.Raw.eqList; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(34,8-34,14); use=FStar.Class.Eq.Raw.fst(34,8-34,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2))
      (HasType @x5 (Prims.list @u1 @x2)))
     (HasType (FStar.Class.Eq.Raw.eqList.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5) Prims.bool))
    :pattern ((FStar.Class.Eq.Raw.eqList.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5))
    :qid token_correspondence_FStar.Class.Eq.Raw.eqList.fuel_instrumented))
  :named token_correspondence_FStar.Class.Eq.Raw.eqList.fuel_instrumented))
; name-token correspondence
;;; Fact-ids: Name FStar.Class.Eq.deq; Namespace FStar.Class.Eq; Name FStar.Class.Eq.Mkdeq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(24,6-24,9); use=FStar.Class.Eq.fst(24,6-24,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Class.Eq.deq@tok @u0) @x1) (FStar.Class.Eq.deq @u0 @x1))
    :pattern ((ApplyTT (FStar.Class.Eq.deq@tok @u0) @x1))
    :pattern ((FStar.Class.Eq.deq @u0 @x1))
    :qid token_correspondence_FStar.Class.Eq.deq@tok))
  :named token_correspondence_FStar.Class.Eq.deq@tok))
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
;;; Fact-ids: Name FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Class.Eq.Raw.deq @u0 @x1)))
     (HasType
      (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2)
      (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u0)))
    :pattern ((FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2))
    :qid typing_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq))
  :named typing_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq))
; free var typing
;;; Fact-ids: Name FStar.Class.Eq.Raw.eqList; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(34,8-34,14); use=FStar.Class.Eq.Raw.fst(34,8-34,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u0))
      (HasType @x3 (Prims.list @u0 @x1))
      (HasType @x4 (Prims.list @u0 @x1)))
     (HasType (FStar.Class.Eq.Raw.eqList @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Class.Eq.Raw.eqList @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Class.Eq.Raw.eqList))
  :named typing_FStar.Class.Eq.Raw.eqList))
; free var typing
;;; Fact-ids: Name FStar.Class.Eq.__proj__Mkdeq__item__raw; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(25,2-25,5); use=FStar.Class.Eq.fst(25,2-25,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Class.Eq.deq @u0 @x1)))
     (HasType (FStar.Class.Eq.__proj__Mkdeq__item__raw @u0 @x1 @x2) (FStar.Class.Eq.Raw.deq @u0 @x1)))
    :pattern ((FStar.Class.Eq.__proj__Mkdeq__item__raw @u0 @x1 @x2))
    :qid typing_FStar.Class.Eq.__proj__Mkdeq__item__raw))
  :named typing_FStar.Class.Eq.__proj__Mkdeq__item__raw))
; free var typing
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(21,4-21,14); use=FStar.Class.Eq.fst(21,4-21,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u0)))
     (HasType (FStar.Class.Eq.decides_eq @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Class.Eq.decides_eq @u0 @x1 @x2))
    :qid typing_FStar.Class.Eq.decides_eq))
  :named typing_FStar.Class.Eq.decides_eq))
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
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
     (HasType (Prims.l_iff @x0 @x1) Prims.prop))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid typing_Prims.l_iff))
  :named typing_Prims.l_iff))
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
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_AmpAmp @x0 @x1) Prims.bool))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid typing_Prims.op_AmpAmp))
  :named typing_Prims.op_AmpAmp))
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
; typing_Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(22,11-22,31); use=FStar.Class.Eq.fst(22,11-22,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x0 @u1 @x2))
    :qid typing_Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68))
  :named typing_Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68))
; typing_Tm_abs_b0301ce656b196b9246e1ad588d670eb
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(22,11-22,31); use=FStar.Class.Eq.fst(22,11-22,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_b0301ce656b196b9246e1ad588d670eb @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_b0301ce656b196b9246e1ad588d670eb @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_b0301ce656b196b9246e1ad588d670eb))
  :named typing_Tm_abs_b0301ce656b196b9246e1ad588d670eb))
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
(declare-fun uu___621 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Eq.fst(46,15-51,13); use=FStar.Class.Eq.fst(46,15-51,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43))
  :named refinement_kinding_Tm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Eq.fst(46,15-51,13); use=FStar.Class.Eq.fst(46,15-51,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.Class.Eq.fst(46,15-51,13); use=FStar.Class.Eq.fst(46,15-51,13)
      ;; def=FStar.Class.Eq.fst(46,15-51,13); use=FStar.Class.Eq.fst(46,15-51,13)
      (or
       ;; def=FStar.Class.Eq.fst(47,4-51,13); use=FStar.Class.Eq.fst(47,4-51,13)
       (Valid
        ;; def=FStar.Class.Eq.fst(47,4-51,13); use=FStar.Class.Eq.fst(47,4-51,13)
        (Prims.precedes @u2 @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x3) @x4 @x5))
       ;; def=FStar.Class.Eq.fst(46,15-51,13); use=FStar.Class.Eq.fst(46,15-51,13)
       (and
        ;; def=FStar.Class.Eq.fst(46,15-46,17); use=FStar.Class.Eq.fst(46,15-46,17)
        (Valid
         ;; def=FStar.Class.Eq.fst(46,15-46,17); use=FStar.Class.Eq.fst(46,15-46,17)
         (Prims.op_Equals_Equals_Equals @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x3) @x4 @x5))
        ;; def=FStar.Class.Eq.fst(47,4-51,13); use=FStar.Class.Eq.fst(47,4-51,13)
        (Valid
         ;; def=FStar.Class.Eq.fst(47,4-51,13); use=FStar.Class.Eq.fst(47,4-51,13)
         (Prims.precedes @u2 @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x3) @x1 @x6))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43))
  :named refinement_interpretation_Tm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43))
; haseq for Tm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Eq.fst(46,15-51,13); use=FStar.Class.Eq.fst(46,15-51,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43))
  :named haseqTm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43))
(declare-fun Tm_refine_c1d4b5787be13be1dbea4a4452a9074c (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Eq.fst(46,33-46,80); use=FStar.Class.Eq.fst(46,33-46,80)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_c1d4b5787be13be1dbea4a4452a9074c @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c1d4b5787be13be1dbea4a4452a9074c @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1d4b5787be13be1dbea4a4452a9074c))
  :named refinement_kinding_Tm_refine_c1d4b5787be13be1dbea4a4452a9074c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Eq.fst(46,33-46,80); use=FStar.Class.Eq.fst(46,33-46,80)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c1d4b5787be13be1dbea4a4452a9074c @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Class.Eq.fst(46,33-46,80)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Class.Eq.fst(46,33-46,38)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.Class.Eq.fst(46,39-46,80); use=FStar.Class.Eq.fst(46,33-46,38)
           (iff
            ;; def=FStar.Class.Eq.fst(46,40-46,65); use=FStar.Class.Eq.fst(46,33-46,38)
            (BoxBool_proj_0
             (FStar.Class.Eq.Raw.eqList
              @u2
              @x3
              (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq
               @u2
               @x3
               (FStar.Class.Eq.__proj__Mkdeq__item__raw @u2 @x3 @x4))
              @x5
              @x6))
            ;; def=FStar.Class.Eq.fst(46,71-46,79); use=FStar.Class.Eq.fst(46,33-46,38)
            (= @x5 @x6)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Class.Eq.fst(46,33-46,80)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Class.Eq.fst(46,33-46,80)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_c1d4b5787be13be1dbea4a4452a9074c.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c1d4b5787be13be1dbea4a4452a9074c @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_c1d4b5787be13be1dbea4a4452a9074c))
  :named refinement_interpretation_Tm_refine_c1d4b5787be13be1dbea4a4452a9074c))
; haseq for Tm_refine_c1d4b5787be13be1dbea4a4452a9074c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Eq.fst(46,33-46,80); use=FStar.Class.Eq.fst(46,33-46,80)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c1d4b5787be13be1dbea4a4452a9074c @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c1d4b5787be13be1dbea4a4452a9074c @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_c1d4b5787be13be1dbea4a4452a9074c))
  :named haseqTm_refine_c1d4b5787be13be1dbea4a4452a9074c))
; xs: list a -> ys: list a {xs << xs \/ xs === xs /\ ys << ys}   -> Lemma (ensures Raw.eqList d.raw.eq xs ys <==> xs == ys)
(declare-fun Tm_arrow_8ce7f347845035918eb1506f63d90d03 (Universe Term Term Term Term) Term)
; kinding_Tm_arrow_8ce7f347845035918eb1506f63d90d03
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Eq.fst(46,15-51,13); use=FStar.Class.Eq.fst(46,15-51,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_8ce7f347845035918eb1506f63d90d03 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_arrow_8ce7f347845035918eb1506f63d90d03 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid kinding_Tm_arrow_8ce7f347845035918eb1506f63d90d03))
  :named kinding_Tm_arrow_8ce7f347845035918eb1506f63d90d03))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Eq.fst(46,15-51,13); use=FStar.Class.Eq.fst(46,15-51,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8ce7f347845035918eb1506f63d90d03 @u2 @x3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8ce7f347845035918eb1506f63d90d03 @u2 @x3 @x4 @x5 @x6)))
    :qid FStar.Class.Eq_pre_typing_Tm_arrow_8ce7f347845035918eb1506f63d90d03))
  :named FStar.Class.Eq_pre_typing_Tm_arrow_8ce7f347845035918eb1506f63d90d03))
; interpretation_Tm_arrow_8ce7f347845035918eb1506f63d90d03
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Eq.fst(46,15-51,13); use=FStar.Class.Eq.fst(46,15-51,13)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8ce7f347845035918eb1506f63d90d03 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Class.Eq.fst(46,15-51,13); use=FStar.Class.Eq.fst(46,15-51,13)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.list @u1 @x2))
          (HasType @x7 (Tm_refine_e18eb426ae433a3a3f8e9e1ef5f97c43 @u1 @x2 @x6 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x6) @x7)
          (Tm_refine_c1d4b5787be13be1dbea4a4452a9074c @u1 @x2 @x5 @x6 @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Class.Eq_interpretation_Tm_arrow_8ce7f347845035918eb1506f63d90d03.1))
      (IsTotFun @x0)
      ;; def=FStar.Class.Eq.fst(46,15-51,13); use=FStar.Class.Eq.fst(46,15-51,13)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 (Prims.list @u1 @x2)) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Class.Eq_interpretation_Tm_arrow_8ce7f347845035918eb1506f63d90d03.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8ce7f347845035918eb1506f63d90d03 @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.Class.Eq_interpretation_Tm_arrow_8ce7f347845035918eb1506f63d90d03))
  :named FStar.Class.Eq_interpretation_Tm_arrow_8ce7f347845035918eb1506f63d90d03))

; xs: list a -> ys: list a -> Lemma (ensures Raw.eqList d.raw.eq xs ys <==> xs == ys)
(declare-fun Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587 (Universe Term Term) Term)
; kinding_Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Eq.fst(46,23-46,80); use=FStar.Class.Eq.fst(46,23-46,80)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587))
  :named kinding_Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Eq.fst(46,23-46,80); use=FStar.Class.Eq.fst(46,23-46,80)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587 @u2 @x3 @x4)))
    :qid FStar.Class.Eq_pre_typing_Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587))
  :named FStar.Class.Eq_pre_typing_Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587))
; interpretation_Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.Eq.fst(46,23-46,80); use=FStar.Class.Eq.fst(46,23-46,80)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587 @u1 @x2 @x3))
     (and
      ;; def=FStar.Class.Eq.fst(46,23-46,80); use=FStar.Class.Eq.fst(46,23-46,80)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Prims.list @u1 @x2)) (HasType @x5 (Prims.list @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_c1d4b5787be13be1dbea4a4452a9074c @u1 @x2 @x3 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Class.Eq_interpretation_Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587.1))
      (IsTotFun @x0)
      ;; def=FStar.Class.Eq.fst(46,23-46,80); use=FStar.Class.Eq.fst(46,23-46,80)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Prims.list @u1 @x2)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Class.Eq_interpretation_Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587 @u1 @x2 @x3)))
    :qid FStar.Class.Eq_interpretation_Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587))
  :named FStar.Class.Eq_interpretation_Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Class.Eq.Raw.eqList @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.eqList@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((FStar.Class.Eq.Raw.eqList @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_6a78b618ca2b350b26d706e9d9466d5b))
  :named @kick_partial_app_6a78b618ca2b350b26d706e9d9466d5b))
; Encoding query formula : forall (a: Type) (d: FStar.Class.Eq.deq a).
;   (forall (xs: Prims.list a)
;       (ys: Prims.list a)
;       (aux:
;       (xs: Prims.list a -> ys: Prims.list a {xs << xs \/ xs === xs /\ ys << ys}
;           -> FStar.Pervasives.Lemma (ensures FStar.Class.Eq.Raw.eqList d.raw.eq xs ys <==> xs == ys)
;       )).
;       (* - Could not prove post-condition *)
;       forall (p: Prims.pure_post Prims.unit).
;         (forall (pure_result: Prims.unit).
;             (FStar.Class.Eq.Raw.eqList d.raw.eq xs ys <==> xs == ys) ==> p pure_result) ==>
;         (forall (k: Prims.pure_post Prims.unit).
;             (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;             (forall (b: a) (b: Prims.list a) (b: a) (b: Prims.list a).
;                 (xs, ys) == (b :: b, b :: b) ==>
;                 (b << xs \/ b === xs /\ b << ys) /\
;                 (forall (any_result: Prims.list a).
;                     b == any_result ==>
;                     (forall (pure_result: Prims.unit).
;                         (FStar.Class.Eq.Raw.eqList d.raw.eq b b <==> b == b) ==> k pure_result))) /\
;             (~(Cons? (xs, ys)._1 && Cons? (xs, ys)._2) ==>
;               ((xs, ys) == ([], []) ==> (forall (any_result: Prims.unit). k any_result)) /\
;               (~(Nil? (xs, ys)._1 && Nil? (xs, ys)._2) ==>
;                 (forall (b: Prims.list a & Prims.list a).
;                     (xs, ys) == b ==> (forall (any_result: Prims.unit). k any_result)))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Class.Eq.decides_eq (FStar.Class.Eq.Raw.eqList d.raw.eq) ==> p pure_result) ==>
;       (forall (b:
;           (xs: Prims.list a -> ys: Prims.list a
;               -> FStar.Pervasives.Lemma
;                 (ensures FStar.Class.Eq.Raw.eqList d.raw.eq xs ys <==> xs == ys)))
;           (pure_result: Prims.unit).
;           (forall (x: Prims.list a) (y: Prims.list a).
;               FStar.Class.Eq.Raw.eqList d.raw.eq x y <==> x == y) ==>
;           (forall (any_result: Prims.unit). p any_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eqList_ok’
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
      (and (HasType @x0 (Tm_type uu___621)) (HasType @x1 (FStar.Class.Eq.deq uu___621 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Class.Eq.fst(45,90-54,4); use=FStar.Class.Eq.fst(45,90-54,4)
       (forall ((@x2 Term) (@x3 Term) (@x4 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.list uu___621 @x0))
           (HasType @x3 (Prims.list uu___621 @x0))
           (HasType @x4 (Tm_arrow_8ce7f347845035918eb1506f63d90d03 uu___621 @x0 @x2 @x3 @x1)))
          ;; def=Prims.fst(373,4-373,44); use=FStar.Class.Eq.fst(45,90-54,4)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 (Prims.pure_post U_zero Prims.unit))
              ;; def=Prims.fst(409,36-409,97); use=FStar.Class.Eq.fst(47,4-51,13)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (or label_1 (HasType @x6 Prims.unit))
                  ;; def=FStar.Class.Eq.fst(46,39-46,80); use=FStar.Class.Eq.fst(47,4-51,13)
                  (or
                   label_2
                   ;; def=FStar.Class.Eq.fst(46,39-46,80); use=FStar.Class.Eq.fst(47,4-51,13)
                   (iff
                    ;; def=FStar.Class.Eq.fst(46,40-46,65); use=FStar.Class.Eq.fst(47,4-51,13)
                    (BoxBool_proj_0
                     (FStar.Class.Eq.Raw.eqList
                      uu___621
                      @x0
                      (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq
                       uu___621
                       @x0
                       (FStar.Class.Eq.__proj__Mkdeq__item__raw uu___621 @x0 @x1))
                      @x2
                      @x3))
                    ;; def=FStar.Class.Eq.fst(46,71-46,79); use=FStar.Class.Eq.fst(47,4-51,13)
                    (= @x2 @x3))))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Class.Eq.fst(47,4-51,13)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.Class.Eq.fst(47,4-51,13)
                  (ApplyTT @x5 @x6)))
                :pattern
                 (;; def=Prims.fst(409,83-409,96); use=FStar.Class.Eq.fst(47,4-51,13)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=FStar.Class.Eq.fst(47,4-51,13)
                   (ApplyTT @x5 @x6)))
                :qid @query.3)))
             ;; def=Prims.fst(368,4-368,99); use=FStar.Class.Eq.fst(47,4-51,13)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                 ;; def=Prims.fst(368,4-368,99); use=FStar.Class.Eq.fst(47,4-51,13)
                 (forall ((@x7 Term))
                  (! (implies
                    ;; def=Prims.fst(368,75-368,81); use=FStar.Class.Eq.fst(47,4-51,13)
                    (Valid
                     ;; def=Prims.fst(368,75-368,81); use=FStar.Class.Eq.fst(47,4-51,13)
                     (ApplyTT @x5 @x7))
                    ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Eq.fst(47,4-51,13)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Eq.fst(47,4-51,13)
                     (ApplyTT @x6 @x7)))
                   :weight 0
                   :pattern ((ApplyTT @x6 @x7))
                   :qid @query.5)))
                ;; def=Prims.fst(355,2-355,39); use=FStar.Class.Eq.fst(47,4-51,13)
                (and
                 ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Eq.fst(47,4-51,13)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Eq.fst(47,4-51,13)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 (Prims.list uu___621 @x0))
                       ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Eq.fst(47,4-51,13)
                       (forall ((@x9 Term))
                        (! (implies
                          (HasType @x9 @x0)
                          ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Eq.fst(47,4-51,13)
                          (forall ((@x10 Term))
                           (! (implies
                             (and
                              (HasType @x10 (Prims.list uu___621 @x0))
                              ;; def=FStar.Class.Eq.fst(47,10-48,18); use=FStar.Class.Eq.fst(47,10-48,18)
                              (=
                               (FStar.Pervasives.Native.Mktuple2
                                uu___621
                                uu___621
                                (Prims.list uu___621 @x0)
                                (Prims.list uu___621 @x0)
                                @x2
                                @x3)
                               (FStar.Pervasives.Native.Mktuple2
                                uu___621
                                uu___621
                                (Prims.list uu___621 @x0)
                                (Prims.list uu___621 @x0)
                                (Prims.Cons uu___621 @x0 @x7 @x8)
                                (Prims.Cons uu___621 @x0 @x9 @x10))))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.Class.Eq.fst(47,4-51,13)
                             (and
                              ;; def=FStar.Class.Eq.fst(46,15-51,13); use=FStar.Class.Eq.fst(49,13-49,15)
                              (or
                               label_3
                               ;; def=FStar.Class.Eq.fst(47,4-51,13); use=FStar.Class.Eq.fst(49,13-49,15)
                               (Valid
                                ;; def=FStar.Class.Eq.fst(47,4-51,13); use=FStar.Class.Eq.fst(49,13-49,15)
                                (Prims.precedes
                                 uu___621
                                 uu___621
                                 (Prims.list uu___621 @x0)
                                 (Prims.list uu___621 @x0)
                                 @x8
                                 @x2))
                               ;; def=FStar.Class.Eq.fst(46,15-51,13); use=FStar.Class.Eq.fst(49,13-49,15)
                               (and
                                ;; def=FStar.Class.Eq.fst(46,15-46,17); use=FStar.Class.Eq.fst(49,13-49,15)
                                (Valid
                                 ;; def=FStar.Class.Eq.fst(46,15-46,17); use=FStar.Class.Eq.fst(49,13-49,15)
                                 (Prims.op_Equals_Equals_Equals
                                  uu___621
                                  (Prims.list uu___621 @x0)
                                  (Prims.list uu___621 @x0)
                                  @x8
                                  @x2))
                                ;; def=FStar.Class.Eq.fst(47,4-51,13); use=FStar.Class.Eq.fst(49,13-49,15)
                                (Valid
                                 ;; def=FStar.Class.Eq.fst(47,4-51,13); use=FStar.Class.Eq.fst(49,13-49,15)
                                 (Prims.precedes
                                  uu___621
                                  uu___621
                                  (Prims.list uu___621 @x0)
                                  (Prims.list uu___621 @x0)
                                  @x10
                                  @x3))))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.Class.Eq.fst(47,4-51,13)
                              (forall ((@x11 Term))
                               (! (implies
                                 (and
                                  (HasType @x11 (Prims.list uu___621 @x0))
                                  ;; def=FStar.Class.Eq.fst(46,18-48,18); use=FStar.Class.Eq.fst(47,4-51,13)
                                  (= @x10 @x11))
                                 ;; def=Prims.fst(409,36-409,97); use=FStar.Class.Eq.fst(49,6-49,9)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType @x12 Prims.unit)
                                     ;; def=FStar.Class.Eq.fst(46,39-46,80); use=FStar.Class.Eq.fst(49,6-49,9)
                                     (iff
                                      ;; def=FStar.Class.Eq.fst(46,40-46,65); use=FStar.Class.Eq.fst(49,6-49,9)
                                      (BoxBool_proj_0
                                       (FStar.Class.Eq.Raw.eqList
                                        uu___621
                                        @x0
                                        (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq
                                         uu___621
                                         @x0
                                         (FStar.Class.Eq.__proj__Mkdeq__item__raw uu___621 @x0 @x1))
                                        @x8
                                        @x10))
                                      ;; def=FStar.Class.Eq.fst(46,71-46,79); use=FStar.Class.Eq.fst(49,6-49,9)
                                      (= @x8 @x10)))
                                    ;; def=Prims.fst(409,83-409,96); use=FStar.Class.Eq.fst(49,6-49,9)
                                    (Valid
                                     ;; def=Prims.fst(409,83-409,96); use=FStar.Class.Eq.fst(49,6-49,9)
                                     (ApplyTT @x6 @x12)))
                                   :qid @query.11)))
                                :qid @query.10))))
                            :qid @query.9)))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6))
                 (implies
                  ;; def=Prims.fst(355,19-355,21); use=FStar.Class.Eq.fst(47,4-51,13)
                  (not
                   ;; def=FStar.Class.Eq.fst(48,6-48,18); use=FStar.Class.Eq.fst(48,6-48,18)
                   (and
                    (BoxBool_proj_0
                     (Prims.uu___is_Cons
                      uu___621
                      @x0
                      (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                       uu___621
                       uu___621
                       (Prims.list uu___621 @x0)
                       (Prims.list uu___621 @x0)
                       (FStar.Pervasives.Native.Mktuple2
                        uu___621
                        uu___621
                        (Prims.list uu___621 @x0)
                        (Prims.list uu___621 @x0)
                        @x2
                        @x3))))
                    (BoxBool_proj_0
                     (Prims.uu___is_Cons
                      uu___621
                      @x0
                      (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                       uu___621
                       uu___621
                       (Prims.list uu___621 @x0)
                       (Prims.list uu___621 @x0)
                       (FStar.Pervasives.Native.Mktuple2
                        uu___621
                        uu___621
                        (Prims.list uu___621 @x0)
                        (Prims.list uu___621 @x0)
                        @x2
                        @x3))))))
                  ;; def=Prims.fst(355,2-355,39); use=FStar.Class.Eq.fst(47,4-51,13)
                  (and
                   (implies
                    ;; def=FStar.Class.Eq.fst(47,10-50,12); use=FStar.Class.Eq.fst(47,10-50,12)
                    (=
                     (FStar.Pervasives.Native.Mktuple2
                      uu___621
                      uu___621
                      (Prims.list uu___621 @x0)
                      (Prims.list uu___621 @x0)
                      @x2
                      @x3)
                     (FStar.Pervasives.Native.Mktuple2
                      uu___621
                      uu___621
                      (Prims.list uu___621 @x0)
                      (Prims.list uu___621 @x0)
                      (Prims.Nil uu___621 @x0)
                      (Prims.Nil uu___621 @x0)))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Class.Eq.fst(47,4-51,13)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 Prims.unit)
                       ;; def=Prims.fst(419,90-419,102); use=FStar.Class.Eq.fst(47,4-51,13)
                       (Valid
                        ;; def=Prims.fst(419,90-419,102); use=FStar.Class.Eq.fst(47,4-51,13)
                        (ApplyTT @x6 @x7)))
                      :qid @query.12)))
                   (implies
                    ;; def=Prims.fst(355,19-355,21); use=FStar.Class.Eq.fst(47,4-51,13)
                    (not
                     ;; def=FStar.Class.Eq.fst(50,6-50,12); use=FStar.Class.Eq.fst(50,6-50,12)
                     (and
                      (BoxBool_proj_0
                       (Prims.uu___is_Nil
                        uu___621
                        @x0
                        (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                         uu___621
                         uu___621
                         (Prims.list uu___621 @x0)
                         (Prims.list uu___621 @x0)
                         (FStar.Pervasives.Native.Mktuple2
                          uu___621
                          uu___621
                          (Prims.list uu___621 @x0)
                          (Prims.list uu___621 @x0)
                          @x2
                          @x3))))
                      (BoxBool_proj_0
                       (Prims.uu___is_Nil
                        uu___621
                        @x0
                        (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                         uu___621
                         uu___621
                         (Prims.list uu___621 @x0)
                         (Prims.list uu___621 @x0)
                         (FStar.Pervasives.Native.Mktuple2
                          uu___621
                          uu___621
                          (Prims.list uu___621 @x0)
                          (Prims.list uu___621 @x0)
                          @x2
                          @x3))))))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Eq.fst(47,4-51,13)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType
                         @x7
                         (FStar.Pervasives.Native.tuple2
                          uu___621
                          uu___621
                          (Prims.list uu___621 @x0)
                          (Prims.list uu___621 @x0)))
                        ;; def=FStar.Class.Eq.fst(47,10-51,7); use=FStar.Class.Eq.fst(47,10-51,7)
                        (=
                         (FStar.Pervasives.Native.Mktuple2
                          uu___621
                          uu___621
                          (Prims.list uu___621 @x0)
                          (Prims.list uu___621 @x0)
                          @x2
                          @x3)
                         @x7))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Class.Eq.fst(47,4-51,13)
                       (forall ((@x8 Term))
                        (! (implies
                          (HasType @x8 Prims.unit)
                          ;; def=Prims.fst(419,90-419,102); use=FStar.Class.Eq.fst(47,4-51,13)
                          (Valid
                           ;; def=Prims.fst(419,90-419,102); use=FStar.Class.Eq.fst(47,4-51,13)
                           (ApplyTT @x6 @x8)))
                         :qid @query.14)))
                      :qid @query.13)))))))
               :qid @query.4)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Class.Eq.fst(45,90-54,4)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_4 (HasType @x3 Prims.unit))
               ;; def=FStar.Class.Eq.fst(45,44-45,88); use=FStar.Class.Eq.fst(45,90-54,4)
               (or
                label_5
                ;; def=FStar.Class.Eq.fst(45,44-45,88); use=FStar.Class.Eq.fst(45,90-54,4)
                (Valid
                 ;; def=FStar.Class.Eq.fst(45,44-45,88); use=FStar.Class.Eq.fst(45,90-54,4)
                 (FStar.Class.Eq.decides_eq
                  uu___621
                  (Prims.list uu___621 @x0)
                  (ApplyTT
                   (ApplyTT (FStar.Class.Eq.Raw.eqList@tok uu___621) @x0)
                   (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq
                    uu___621
                    @x0
                    (FStar.Class.Eq.__proj__Mkdeq__item__raw uu___621 @x0 @x1)))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Class.Eq.fst(45,90-54,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Class.Eq.fst(45,90-54,4)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Class.Eq.fst(45,90-54,4)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Class.Eq.fst(45,90-54,4)
                (ApplyTT @x2 @x3)))
             :qid @query.16)))
          ;; def=Prims.fst(381,28-381,49); use=FStar.Class.Eq.fst(45,90-54,4)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 (Tm_arrow_10f4afa60f1c4e9b0f8c53538a13a587 uu___621 @x0 @x1))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Class.Eq.fst(53,12-53,26)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.unit)
                 ;; def=FStar.Classical.fsti(233,12-233,43); use=FStar.Class.Eq.fst(53,12-53,26)
                 (forall ((@x5 Term) (@x6 Term))
                  (! (implies
                    (and
                     (HasType @x5 (Prims.list uu___621 @x0))
                     (HasType @x6 (Prims.list uu___621 @x0)))
                    ;; def=FStar.Class.Eq.fst(46,39-46,80); use=FStar.Class.Eq.fst(53,12-53,26)
                    (iff
                     ;; def=FStar.Class.Eq.fst(46,40-46,65); use=FStar.Class.Eq.fst(53,12-53,26)
                     (BoxBool_proj_0
                      (FStar.Class.Eq.Raw.eqList
                       uu___621
                       @x0
                       (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq
                        uu___621
                        @x0
                        (FStar.Class.Eq.__proj__Mkdeq__item__raw uu___621 @x0 @x1))
                       @x5
                       @x6))
                     ;; def=FStar.Class.Eq.fst(46,71-46,79); use=FStar.Class.Eq.fst(53,12-53,26)
                     (= @x5 @x6)))
                   :qid @query.19)))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Class.Eq.fst(45,90-54,4)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 Prims.unit)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.Class.Eq.fst(45,90-54,4)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.Class.Eq.fst(45,90-54,4)
                    (ApplyTT @x2 @x5)))
                  :qid @query.20)))
               :qid @query.18)))
            :qid @query.17)))
         :qid @query.15))))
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

; QUERY ID: (FStar.Class.Eq.eqList_ok, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Class.Eq.Raw.eq (Universe Term) Term)
(declare-fun FStar.Class.Eq.Raw.eq@tok (Universe) Term)
(declare-fun FStar.Class.Eq.Raw.eq_list (Universe Term Term) Term)
(declare-fun Tm_abs_0ab4a512050f73d16606b08b7437da0a (Universe Term) Term)
; {| projectee: deq a |} -> _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f (Universe) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee (Term Universe) Term)
; {| projectee: deq a |} -> _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_e658922e3ec9102a9db511026f787fd5 (Universe Term) Term)
; _: a -> Prims.bool
(declare-fun Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 (Term Universe) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_list; Namespace FStar.Class.Eq.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Eq.Raw.eq @u0 @x1) (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u0) @x1))
    :pattern ((FStar.Class.Eq.Raw.eq @u0 @x1))
    :qid @kick_partial_app_06dc8383cfe569e22725d05225820384))
  :named @kick_partial_app_06dc8383cfe569e22725d05225820384))
; kick_partial_app
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_pair; Namespace FStar.Class.Eq.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Eq.Raw.eq @u0 @x1) (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u0) @x1))
    :pattern ((FStar.Class.Eq.Raw.eq @u0 @x1))
    :qid @kick_partial_app_24f876a72b588ddfadb52d59eb3b8160))
  :named @kick_partial_app_24f876a72b588ddfadb52d59eb3b8160))
; kick_partial_app
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_pair; Namespace FStar.Class.Eq.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Eq.Raw.eq @u0 @x1) (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u0) @x1))
    :pattern ((FStar.Class.Eq.Raw.eq @u0 @x1))
    :qid @kick_partial_app_45798cf7a76806c47412dadea7569ae8))
  :named @kick_partial_app_45798cf7a76806c47412dadea7569ae8))
; kick_partial_app
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_option; Namespace FStar.Class.Eq.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Eq.Raw.eq @u0 @x1) (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u0) @x1))
    :pattern ((FStar.Class.Eq.Raw.eq @u0 @x1))
    :qid @kick_partial_app_5877e286a5ccc8217940fbc481448648))
  :named @kick_partial_app_5877e286a5ccc8217940fbc481448648))
; kick_partial_app
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_either; Namespace FStar.Class.Eq.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Eq.Raw.eq @u0 @x1) (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u0) @x1))
    :pattern ((FStar.Class.Eq.Raw.eq @u0 @x1))
    :qid @kick_partial_app_7d4edea585566c916239911b8521a89f))
  :named @kick_partial_app_7d4edea585566c916239911b8521a89f))
; kick_partial_app
;;; Fact-ids: Name FStar.Class.Eq.Raw.op_Equals; Namespace FStar.Class.Eq.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Eq.Raw.eq @u0 @x1) (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u0) @x1))
    :pattern ((FStar.Class.Eq.Raw.eq @u0 @x1))
    :qid @kick_partial_app_8e556ba72cc5ce4a53b9365485221da4))
  :named @kick_partial_app_8e556ba72cc5ce4a53b9365485221da4))
; kick_partial_app
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_either; Namespace FStar.Class.Eq.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Eq.Raw.eq @u0 @x1) (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u0) @x1))
    :pattern ((FStar.Class.Eq.Raw.eq @u0 @x1))
    :qid @kick_partial_app_aa54b7a0445a74fd7d2df15a0a687416))
  :named @kick_partial_app_aa54b7a0445a74fd7d2df15a0a687416))
; interpretation_Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,10-19,4)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f @u1))
     (and
      ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,10-19,4)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_e658922e3ec9102a9db511026f787fd5 @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f @u1)))
    :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f))
  :named FStar.Class.Eq.Raw_interpretation_Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f))
; interpretation_Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,10-19,21); use=FStar.Class.Eq.Raw.fst(18,10-19,4)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee @x1 @u2))
     (and
      ;; def=FStar.Class.Eq.Raw.fst(18,10-19,21); use=FStar.Class.Eq.Raw.fst(18,10-19,4)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee @x1 @u2)))
    :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee))
  :named FStar.Class.Eq.Raw_interpretation_Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee))
; interpretation_Tm_arrow_e658922e3ec9102a9db511026f787fd5
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,10-19,4)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e658922e3ec9102a9db511026f787fd5 @u1 @x2))
     (and
      ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,10-19,4)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Class.Eq.Raw.deq @u1 @x2))
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee @x2 @u1)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_e658922e3ec9102a9db511026f787fd5.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e658922e3ec9102a9db511026f787fd5 @u1 @x2)))
    :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_e658922e3ec9102a9db511026f787fd5))
  :named FStar.Class.Eq.Raw_interpretation_Tm_arrow_e658922e3ec9102a9db511026f787fd5))
; interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: Name FStar.List.Tot.Base.existsb; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.bool))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
; Equation for FStar.Class.Eq.Raw.eq
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Eq.Raw.eq @u0 @x1) (Tm_abs_0ab4a512050f73d16606b08b7437da0a @u0 @x1))
    :pattern ((FStar.Class.Eq.Raw.eq @u0 @x1))
    :qid equation_FStar.Class.Eq.Raw.eq))
  :named equation_FStar.Class.Eq.Raw.eq))
; Equation for FStar.Class.Eq.Raw.eq_list
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_list; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(40,9-40,16); use=FStar.Class.Eq.Raw.fst(40,9-40,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.Eq.Raw.eq_list @u0 @x1 @x2)
     (FStar.Class.Eq.Raw.Mkdeq
      @u0
      (Prims.list @u0 @x1)
      (ApplyTT
       (ApplyTT (FStar.Class.Eq.Raw.eqList@tok @u0) @x1)
       (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u0) @x1) @x2))))
    :pattern ((FStar.Class.Eq.Raw.eq_list @u0 @x1 @x2))
    :qid equation_FStar.Class.Eq.Raw.eq_list))
  :named equation_FStar.Class.Eq.Raw.eq_list))
; function token typing
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Class.Eq.Raw.eq@tok @u0) (Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f @u0))
    :pattern ((FStar.Class.Eq.Raw.eq@tok @u0))
    :qid function_token_typing_FStar.Class.Eq.Raw.eq))
  :named function_token_typing_FStar.Class.Eq.Raw.eq))
; interpretation_Tm_abs_0ab4a512050f73d16606b08b7437da0a
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,0-20,1); use=FStar.Class.Eq.Raw.fst(18,0-20,1)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0ab4a512050f73d16606b08b7437da0a @u1 @x2) @x0)
     (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u1 @x2 @x0))
    :pattern ((ApplyTT (Tm_abs_0ab4a512050f73d16606b08b7437da0a @u1 @x2) @x0))
    :qid interpretation_Tm_abs_0ab4a512050f73d16606b08b7437da0a))
  :named interpretation_Tm_abs_0ab4a512050f73d16606b08b7437da0a))
; kinding_Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,10-19,4)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f))
  :named kinding_Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f))
; kinding_Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,10-19,21); use=FStar.Class.Eq.Raw.fst(18,10-19,4)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee))
  :named kinding_Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee))
; kinding_Tm_arrow_e658922e3ec9102a9db511026f787fd5
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,10-19,4)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_e658922e3ec9102a9db511026f787fd5 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_e658922e3ec9102a9db511026f787fd5 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e658922e3ec9102a9db511026f787fd5))
  :named kinding_Tm_arrow_e658922e3ec9102a9db511026f787fd5))
; kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: Name FStar.List.Tot.Base.existsb; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
; Name-token correspondence
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
    (forall ((@x1 Term))
     (! (= (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u0) @x1) (FStar.Class.Eq.Raw.eq @u0 @x1))
      :pattern ((ApplyTT (FStar.Class.Eq.Raw.eq@tok @u0) @x1))
      :pattern ((FStar.Class.Eq.Raw.eq @u0 @x1))
      :qid token_correspondence_FStar.Class.Eq.Raw.eq.1))
    :pattern ((FStar.Class.Eq.Raw.eq@tok @u0))
    :qid token_correspondence_FStar.Class.Eq.Raw.eq))
  :named token_correspondence_FStar.Class.Eq.Raw.eq))
; free var typing
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Class.Eq.Raw.eq @u0 @x1) (Tm_arrow_e658922e3ec9102a9db511026f787fd5 @u0 @x1)))
    :pattern ((FStar.Class.Eq.Raw.eq @u0 @x1))
    :qid typing_FStar.Class.Eq.Raw.eq))
  :named typing_FStar.Class.Eq.Raw.eq))
; free var typing
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_list; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(40,9-40,16); use=FStar.Class.Eq.Raw.fst(40,9-40,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Class.Eq.Raw.deq @u0 @x1)))
     (HasType
      (FStar.Class.Eq.Raw.eq_list @u0 @x1 @x2)
      (FStar.Class.Eq.Raw.deq @u0 (Prims.list @u0 @x1))))
    :pattern ((FStar.Class.Eq.Raw.eq_list @u0 @x1 @x2))
    :qid typing_FStar.Class.Eq.Raw.eq_list))
  :named typing_FStar.Class.Eq.Raw.eq_list))
; typing_Tm_abs_0ab4a512050f73d16606b08b7437da0a
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,0-20,1); use=FStar.Class.Eq.Raw.fst(18,0-20,1)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_0ab4a512050f73d16606b08b7437da0a @u0 @x1)
     (Tm_arrow_e658922e3ec9102a9db511026f787fd5 @u0 @x1))
    :pattern ((Tm_abs_0ab4a512050f73d16606b08b7437da0a @u0 @x1))
    :qid typing_Tm_abs_0ab4a512050f73d16606b08b7437da0a))
  :named typing_Tm_abs_0ab4a512050f73d16606b08b7437da0a))
(push) ;; push{1
; universe local constant
(declare-fun uu___67 () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Class.Eq.Raw.eqList @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.eqList@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((FStar.Class.Eq.Raw.eqList @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_a117b333bbacee416bb6744a5cd79da6))
  :named @kick_partial_app_a117b333bbacee416bb6744a5cd79da6))
; Encoding query formula : forall ('a: Type) (d: FStar.Class.Eq.deq 'a).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     FStar.Class.Eq.decides_eq (FStar.Class.Eq.Raw.eqList d.raw.eq) ==>
;     FStar.Class.Eq.decides_eq (FStar.Class.Eq.Raw.eq_list d.raw).eq
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq_list’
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
      (and (HasType @x0 (Tm_type uu___67)) (HasType @x1 (FStar.Class.Eq.deq uu___67 @x0)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.Class.Eq.fst(58,11-58,20)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.unit)
          ;; def=FStar.Class.Eq.fst(45,44-45,88); use=FStar.Class.Eq.fst(58,11-58,20)
          (Valid
           ;; def=FStar.Class.Eq.fst(45,44-45,88); use=FStar.Class.Eq.fst(58,11-58,20)
           (FStar.Class.Eq.decides_eq
            uu___67
            (Prims.list uu___67 @x0)
            (ApplyTT
             (ApplyTT (FStar.Class.Eq.Raw.eqList@tok uu___67) @x0)
             (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq
              uu___67
              @x0
              (FStar.Class.Eq.__proj__Mkdeq__item__raw uu___67 @x0 @x1))))))
         ;; def=FStar.Class.Eq.fst(26,18-26,37); use=FStar.Class.Eq.fst(58,11-58,22)
         (or
          label_1
          ;; def=FStar.Class.Eq.fst(26,18-26,37); use=FStar.Class.Eq.fst(58,11-58,22)
          (Valid
           ;; def=FStar.Class.Eq.fst(26,18-26,37); use=FStar.Class.Eq.fst(58,11-58,22)
           (FStar.Class.Eq.decides_eq
            uu___67
            (Prims.list uu___67 @x0)
            (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq
             uu___67
             (Prims.list uu___67 @x0)
             (FStar.Class.Eq.Raw.eq_list
              uu___67
              @x0
              (FStar.Class.Eq.__proj__Mkdeq__item__raw uu___67 @x0 @x1)))))))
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

; QUERY ID: (FStar.Class.Eq.eq_list, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Class.Eq.Raw.eq_pair (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.Class.Eq.deq_raw_deq (Universe Term Term) Term)
(declare-fun Tm_abs_fd4013bf28e77ddc3e46fcfa27a1ae90 (Universe Universe Term Term Term Term) Term)
; _: 'a & 'b -> _: 'a & 'b -> Prims.bool
(declare-fun Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e (Universe Universe Term Term) Term)
; interpretation_Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_pair; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Class.Eq.Raw.fst(45,2-45,44)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Class.Eq.Raw.fst(45,2-45,44)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
          (HasType @x6 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Class.Eq.Raw.fst(45,2-45,44)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
         (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e @u1 @u2 @x3 @x4)))
    :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e))
  :named FStar.Class.Eq.Raw_interpretation_Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e))
; Equation for FStar.Class.Eq.Raw.eq_pair
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_pair; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(44,9-44,16); use=FStar.Class.Eq.Raw.fst(44,9-44,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Class.Eq.Raw.eq_pair @u0 @u1 @x2 @x3 @x4 @x5)
     (FStar.Class.Eq.Raw.Mkdeq
      (U_max @u1 @u0)
      (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)
      (Tm_abs_fd4013bf28e77ddc3e46fcfa27a1ae90 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Class.Eq.Raw.eq_pair @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Class.Eq.Raw.eq_pair))
  :named equation_FStar.Class.Eq.Raw.eq_pair))
; Equation for FStar.Class.Eq.deq_raw_deq
;;; Fact-ids: Name FStar.Class.Eq.deq_raw_deq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(30,9-30,20); use=FStar.Class.Eq.fst(30,9-30,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.Eq.deq_raw_deq @u0 @x1 @x2)
     (FStar.Class.Eq.__proj__Mkdeq__item__raw @u0 @x1 @x2))
    :pattern ((FStar.Class.Eq.deq_raw_deq @u0 @x1 @x2))
    :qid equation_FStar.Class.Eq.deq_raw_deq))
  :named equation_FStar.Class.Eq.deq_raw_deq))
; interpretation_Tm_abs_fd4013bf28e77ddc3e46fcfa27a1ae90
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_pair; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(45,27-45,43); use=FStar.Class.Eq.Raw.fst(45,27-45,43)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_fd4013bf28e77ddc3e46fcfa27a1ae90 @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1)
     (let
       ((@lb8
         (FStar.Pervasives.Native.Mktuple2
          (U_max @u3 @u2)
          (U_max @u3 @u2)
          (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
          (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
          @x0
          @x1)))
      (Prims.op_AmpAmp
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u2) @x4) @x6)
         (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb8)))
        (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb8)))
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u3) @x5) @x7)
         (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb8)))
        (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb8))))))
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_fd4013bf28e77ddc3e46fcfa27a1ae90 @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1))
    :qid interpretation_Tm_abs_fd4013bf28e77ddc3e46fcfa27a1ae90))
  :named interpretation_Tm_abs_fd4013bf28e77ddc3e46fcfa27a1ae90))
; kinding_Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_pair; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Class.Eq.Raw.fst(45,2-45,44)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e))
  :named kinding_Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e))
; free var typing
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_pair; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(44,9-44,16); use=FStar.Class.Eq.Raw.fst(44,9-44,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Class.Eq.Raw.deq @u0 @x2))
      (HasType @x5 (FStar.Class.Eq.Raw.deq @u1 @x3)))
     (HasType
      (FStar.Class.Eq.Raw.eq_pair @u0 @u1 @x2 @x3 @x4 @x5)
      (FStar.Class.Eq.Raw.deq (U_max @u1 @u0) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
    :pattern ((FStar.Class.Eq.Raw.eq_pair @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Class.Eq.Raw.eq_pair))
  :named typing_FStar.Class.Eq.Raw.eq_pair))
; free var typing
;;; Fact-ids: Name FStar.Class.Eq.deq_raw_deq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(30,9-30,20); use=FStar.Class.Eq.fst(30,9-30,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Class.Eq.deq @u0 @x1)))
     (HasType (FStar.Class.Eq.deq_raw_deq @u0 @x1 @x2) (FStar.Class.Eq.Raw.deq @u0 @x1)))
    :pattern ((FStar.Class.Eq.deq_raw_deq @u0 @x1 @x2))
    :qid typing_FStar.Class.Eq.deq_raw_deq))
  :named typing_FStar.Class.Eq.deq_raw_deq))
; typing_Tm_abs_fd4013bf28e77ddc3e46fcfa27a1ae90
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_pair; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(45,27-45,43); use=FStar.Class.Eq.Raw.fst(45,27-45,43)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_fd4013bf28e77ddc3e46fcfa27a1ae90 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_56f6997a0cf4afc1463f23cdabc34e3e @u0 @u1 @x2 @x3))
    :pattern ((Tm_abs_fd4013bf28e77ddc3e46fcfa27a1ae90 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_fd4013bf28e77ddc3e46fcfa27a1ae90))
  :named typing_Tm_abs_fd4013bf28e77ddc3e46fcfa27a1ae90))
(push) ;; push{1
; universe local constant
(declare-fun uu___122 () Universe)
; universe local constant
(declare-fun uu___123 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall ('a: Type) ('b: Type) (_: FStar.Class.Eq.deq 'a) (_: FStar.Class.Eq.deq 'b).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == 'a & 'b ==>
;     (forall (return_val: FStar.Class.Eq.Raw.deq ('a & 'b)).
;         return_val ==
;         FStar.Class.Eq.Raw.eq_pair (FStar.Class.Eq.deq_raw_deq 'a _)
;           (FStar.Class.Eq.deq_raw_deq 'b _) ==>
;         FStar.Class.Eq.decides_eq (FStar.Class.Eq.Raw.eq_pair (FStar.Class.Eq.deq_raw_deq 'a _)
;               (FStar.Class.Eq.deq_raw_deq 'b _))
;             .eq)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq_pair’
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
       (HasType @x0 (Tm_type uu___122))
       (HasType @x1 (Tm_type uu___123))
       (HasType @x2 (FStar.Class.Eq.deq uu___122 @x0))
       (HasType @x3 (FStar.Class.Eq.deq uu___123 @x1)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Class.Eq.fst(62,2-63,14)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type (U_max uu___122 uu___123)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Class.Eq.fst(62,2-63,14)
          (= @x4 (FStar.Pervasives.Native.tuple2 uu___122 uu___123 @x0 @x1)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Class.Eq.fst(62,2-63,14)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType
              @x5
              (FStar.Class.Eq.Raw.deq
               (U_max uu___122 uu___123)
               (FStar.Pervasives.Native.tuple2 uu___122 uu___123 @x0 @x1)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.Class.Eq.fst(62,2-63,14)
             (=
              @x5
              (FStar.Class.Eq.Raw.eq_pair
               uu___122
               uu___123
               @x0
               @x1
               (FStar.Class.Eq.deq_raw_deq uu___122 @x0 @x2)
               (FStar.Class.Eq.deq_raw_deq uu___123 @x1 @x3))))
            ;; def=FStar.Class.Eq.fst(26,18-26,37); use=FStar.Class.Eq.fst(63,11-63,13)
            (or
             label_1
             ;; def=FStar.Class.Eq.fst(26,18-26,37); use=FStar.Class.Eq.fst(63,11-63,13)
             (Valid
              ;; def=FStar.Class.Eq.fst(26,18-26,37); use=FStar.Class.Eq.fst(63,11-63,13)
              (FStar.Class.Eq.decides_eq
               (U_max uu___122 uu___123)
               (FStar.Pervasives.Native.tuple2 uu___122 uu___123 @x0 @x1)
               (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq
                (U_max uu___122 uu___123)
                (FStar.Pervasives.Native.tuple2 uu___122 uu___123 @x0 @x1)
                (FStar.Class.Eq.Raw.eq_pair
                 uu___122
                 uu___123
                 @x0
                 @x1
                 (FStar.Class.Eq.deq_raw_deq uu___122 @x0 @x2)
                 (FStar.Class.Eq.deq_raw_deq uu___123 @x1 @x3)))))))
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

; QUERY ID: (FStar.Class.Eq.eq_pair, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Class.Eq.Raw.eq_option (Universe Term Term) Term)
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
(declare-fun Tm_abs_23adfb61051e2070426453c5d22fab3b (Universe Term Term) Term)
; o1: FStar.Pervasives.Native.option 'a -> o2: FStar.Pervasives.Native.option 'a -> Prims.bool
(declare-fun Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28 (Universe Term) Term)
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
; interpretation_Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_option; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,11-32,19); use=FStar.Class.Eq.Raw.fst(49,2-53,21)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28 @u1 @x2))
     (and
      ;; def=FStar.Pervasives.Native.fst(32,11-32,19); use=FStar.Class.Eq.Raw.fst(49,2-53,21)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.Pervasives.Native.option @u1 @x2))
          (HasType @x4 (FStar.Pervasives.Native.option @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(32,11-32,19); use=FStar.Class.Eq.Raw.fst(49,2-53,21)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Pervasives.Native.option @u1 @x2))
         (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28 @u1 @x2)))
    :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28))
  :named FStar.Class.Eq.Raw_interpretation_Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28))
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
; Equation for FStar.Class.Eq.Raw.eq_option
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_option; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(48,9-48,18); use=FStar.Class.Eq.Raw.fst(48,9-48,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.Eq.Raw.eq_option @u0 @x1 @x2)
     (FStar.Class.Eq.Raw.Mkdeq
      @u0
      (FStar.Pervasives.Native.option @u0 @x1)
      (Tm_abs_23adfb61051e2070426453c5d22fab3b @u0 @x1 @x2)))
    :pattern ((FStar.Class.Eq.Raw.eq_option @u0 @x1 @x2))
    :qid equation_FStar.Class.Eq.Raw.eq_option))
  :named equation_FStar.Class.Eq.Raw.eq_option))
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
; interpretation_Tm_abs_23adfb61051e2070426453c5d22fab3b
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_option; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(50,4-53,19); use=FStar.Class.Eq.Raw.fst(50,4-53,19)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_23adfb61051e2070426453c5d22fab3b @u2 @x3 @x4) @x0) @x1)
     (let
       ((@lb5
         (FStar.Pervasives.Native.Mktuple2
          @u2
          @u2
          (FStar.Pervasives.Native.option @u2 @x3)
          (FStar.Pervasives.Native.option @u2 @x3)
          @x0
          @x1)))
      (ite
       (and
        (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
        (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
       (BoxBool true)
       (ite
        (and
         (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
         (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u2) @x3) @x4)
          (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
        (BoxBool false)))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_23adfb61051e2070426453c5d22fab3b @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_23adfb61051e2070426453c5d22fab3b))
  :named interpretation_Tm_abs_23adfb61051e2070426453c5d22fab3b))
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
; kinding_Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_option; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,11-32,19); use=FStar.Class.Eq.Raw.fst(49,2-53,21)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28))
  :named kinding_Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28))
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
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_option; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(48,9-48,18); use=FStar.Class.Eq.Raw.fst(48,9-48,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Class.Eq.Raw.deq @u0 @x1)))
     (HasType
      (FStar.Class.Eq.Raw.eq_option @u0 @x1 @x2)
      (FStar.Class.Eq.Raw.deq @u0 (FStar.Pervasives.Native.option @u0 @x1))))
    :pattern ((FStar.Class.Eq.Raw.eq_option @u0 @x1 @x2))
    :qid typing_FStar.Class.Eq.Raw.eq_option))
  :named typing_FStar.Class.Eq.Raw.eq_option))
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
; typing_Tm_abs_23adfb61051e2070426453c5d22fab3b
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_option; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(50,4-53,19); use=FStar.Class.Eq.Raw.fst(50,4-53,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_23adfb61051e2070426453c5d22fab3b @u0 @x1 @x2)
     (Tm_arrow_4f370148d27b1bd5cab2e90b4368ac28 @u0 @x1))
    :pattern ((Tm_abs_23adfb61051e2070426453c5d22fab3b @u0 @x1 @x2))
    :qid typing_Tm_abs_23adfb61051e2070426453c5d22fab3b))
  :named typing_Tm_abs_23adfb61051e2070426453c5d22fab3b))
(push) ;; push{1
; universe local constant
(declare-fun uu___95 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall ('a: Type) (_: FStar.Class.Eq.deq 'a).
;   (* - Could not prove post-condition *)
;   FStar.Class.Eq.decides_eq (FStar.Class.Eq.Raw.eq_option (FStar.Class.Eq.deq_raw_deq 'a _)).eq
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq_option’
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
      (and (HasType @x0 (Tm_type uu___95)) (HasType @x1 (FStar.Class.Eq.deq uu___95 @x0)))
      ;; def=FStar.Class.Eq.fst(26,18-26,37); use=FStar.Class.Eq.fst(68,11-68,13)
      (or
       label_1
       ;; def=FStar.Class.Eq.fst(26,18-26,37); use=FStar.Class.Eq.fst(68,11-68,13)
       (Valid
        ;; def=FStar.Class.Eq.fst(26,18-26,37); use=FStar.Class.Eq.fst(68,11-68,13)
        (FStar.Class.Eq.decides_eq
         uu___95
         (FStar.Pervasives.Native.option uu___95 @x0)
         (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq
          uu___95
          (FStar.Pervasives.Native.option uu___95 @x0)
          (FStar.Class.Eq.Raw.eq_option uu___95 @x0 (FStar.Class.Eq.deq_raw_deq uu___95 @x0 @x1)))))))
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

; QUERY ID: (FStar.Class.Eq.eq_option, 1)
; STATUS: unsat
