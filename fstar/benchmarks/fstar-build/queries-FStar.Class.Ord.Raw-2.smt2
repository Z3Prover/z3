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
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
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
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
; _: 'a -> _: 'a -> order
(declare-fun Tm_arrow_27cc418849843b85d0602c792e95b965 (Term Universe) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_89658856f370356e96101c71b04a880c (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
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
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 132 (Term_constr_id (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple2))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple2))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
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
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Class.Eq.Raw.deq@tok @u0) @x1) (FStar.Class.Eq.Raw.deq @u0 @x1))
    :pattern ((ApplyTT (FStar.Class.Eq.Raw.deq@tok @u0) @x1))
    :pattern ((FStar.Class.Eq.Raw.deq @u0 @x1))
    :qid token_correspondence_FStar.Class.Eq.Raw.deq@tok))
  :named token_correspondence_FStar.Class.Eq.Raw.deq@tok))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
(declare-fun uu___14 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (d: FStar.Class.Ord.Raw.ord a).
;   (* - Could not prove post-condition *)
;   forall (x: FStar.Pervasives.Native.option a) (y: FStar.Pervasives.Native.option a).
;     (* - Could not prove post-condition *)
;     forall (k: Prims.pure_post FStar.Order.order).
;       (forall (x: FStar.Order.order). {:pattern Prims.guard_free (k x)} k x) ==>
;       ~(None? (x, y)._1 && None? (x, y)._2) /\ ~(Some? (x, y)._1 && None? (x, y)._2) /\
;       ~(None? (x, y)._1 && Some? (x, y)._2) /\ ~(Some? (x, y)._1 && Some? (x, y)._2) ==>
;       Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ord_option’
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
      (and (HasType @x0 (Tm_type uu___14)) (HasType @x1 (FStar.Class.Ord.Raw.ord uu___14 @x0)))
      ;; def=FStar.Class.Ord.Raw.fst(93,3-99,12); use=FStar.Class.Ord.Raw.fst(93,3-99,12)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (FStar.Pervasives.Native.option uu___14 @x0))
          (HasType @x3 (FStar.Pervasives.Native.option uu___14 @x0)))
         ;; def=FStar.Class.Ord.Raw.fst(93,3-99,12); use=FStar.Class.Ord.Raw.fst(93,3-99,12)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero FStar.Order.order))
             ;; def=Prims.fst(368,29-368,90); use=FStar.Class.Ord.Raw.fst(94,21-98,37)
             (forall ((@x5 Term))
              (! ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(94,21-98,37)
               (Valid
                ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(94,21-98,37)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.3))
             ;; def=FStar.Class.Ord.Raw.fst(95,12-95,22); use=FStar.Class.Ord.Raw.fst(95,12-95,22)
             (not
              ;; def=FStar.Class.Ord.Raw.fst(95,12-95,22); use=FStar.Class.Ord.Raw.fst(95,12-95,22)
              (and
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_None
                 uu___14
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___14
                  uu___14
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___14
                   uu___14
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   @x2
                   @x3))))
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_None
                 uu___14
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___14
                  uu___14
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___14
                   uu___14
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   @x2
                   @x3))))))
             ;; def=FStar.Class.Ord.Raw.fst(96,12-96,24); use=FStar.Class.Ord.Raw.fst(96,12-96,24)
             (not
              ;; def=FStar.Class.Ord.Raw.fst(96,12-96,24); use=FStar.Class.Ord.Raw.fst(96,12-96,24)
              (and
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_Some
                 uu___14
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___14
                  uu___14
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___14
                   uu___14
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   @x2
                   @x3))))
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_None
                 uu___14
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___14
                  uu___14
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___14
                   uu___14
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   @x2
                   @x3))))))
             ;; def=FStar.Class.Ord.Raw.fst(97,12-97,24); use=FStar.Class.Ord.Raw.fst(97,12-97,24)
             (not
              ;; def=FStar.Class.Ord.Raw.fst(97,12-97,24); use=FStar.Class.Ord.Raw.fst(97,12-97,24)
              (and
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_None
                 uu___14
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___14
                  uu___14
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___14
                   uu___14
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   @x2
                   @x3))))
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_Some
                 uu___14
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___14
                  uu___14
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___14
                   uu___14
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   @x2
                   @x3))))))
             ;; def=FStar.Class.Ord.Raw.fst(98,12-98,26); use=FStar.Class.Ord.Raw.fst(98,12-98,26)
             (not
              ;; def=FStar.Class.Ord.Raw.fst(98,12-98,26); use=FStar.Class.Ord.Raw.fst(98,12-98,26)
              (and
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_Some
                 uu___14
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___14
                  uu___14
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___14
                   uu___14
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   @x2
                   @x3))))
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_Some
                 uu___14
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___14
                  uu___14
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.option uu___14 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___14
                   uu___14
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   (FStar.Pervasives.Native.option uu___14 @x0)
                   @x2
                   @x3)))))))
            label_1)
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

; QUERY ID: (FStar.Class.Ord.Raw.ord_option, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq (Universe Term Term) Term)
(declare-fun FStar.Class.Eq.Raw.eq (Universe Term) Term)
(declare-fun FStar.Class.Eq.Raw.eq@tok (Universe) Term)
(declare-fun FStar.Class.Eq.Raw.eq_either (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.Class.Ord.Raw.__proj__Mkord__item__super (Universe Term Term) Term)
(declare-fun FStar.Class.Ord.Raw.ord_eq (Universe Term Term) Term)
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
(declare-fun Tm_abs_0ab4a512050f73d16606b08b7437da0a (Universe Term) Term)
(declare-fun Tm_abs_98a38016c3802d695b086baee6336faa (Universe Universe Term Term Term Term) Term)
; x: FStar.Pervasives.either 'a 'b -> y: FStar.Pervasives.either 'a 'b -> Prims.bool
(declare-fun Tm_arrow_2210da704a263092dca4c4b60427aa12 (Universe Universe Term Term) Term)
; {| projectee: deq a |} -> _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_276da83bf6f8c6e42fa520f7cbadc50f (Universe) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_a2ee82c878ca2b2b70d3b22e260f40ee (Term Universe) Term)
; {| projectee: deq a |} -> _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_e658922e3ec9102a9db511026f787fd5 (Universe Term) Term)
; _: a -> Prims.bool
(declare-fun Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 (Term Universe) Term)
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
; interpretation_Tm_arrow_2210da704a263092dca4c4b60427aa12
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_either; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Class.Eq.Raw.fst(57,2-61,21)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2210da704a263092dca4c4b60427aa12 @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Class.Eq.Raw.fst(57,2-61,21)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
          (HasType @x6 (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_2210da704a263092dca4c4b60427aa12.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Class.Eq.Raw.fst(57,2-61,21)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
         (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_2210da704a263092dca4c4b60427aa12.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2210da704a263092dca4c4b60427aa12 @u1 @u2 @x3 @x4)))
    :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_2210da704a263092dca4c4b60427aa12))
  :named FStar.Class.Eq.Raw_interpretation_Tm_arrow_2210da704a263092dca4c4b60427aa12))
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
; Equation for FStar.Class.Eq.Raw.eq
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Class.Eq.Raw.eq @u0 @x1) (Tm_abs_0ab4a512050f73d16606b08b7437da0a @u0 @x1))
    :pattern ((FStar.Class.Eq.Raw.eq @u0 @x1))
    :qid equation_FStar.Class.Eq.Raw.eq))
  :named equation_FStar.Class.Eq.Raw.eq))
; Equation for FStar.Class.Eq.Raw.eq_either
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_either; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(56,9-56,18); use=FStar.Class.Eq.Raw.fst(56,9-56,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Class.Eq.Raw.eq_either @u0 @u1 @x2 @x3 @x4 @x5)
     (FStar.Class.Eq.Raw.Mkdeq
      (U_max @u1 @u0)
      (FStar.Pervasives.either @u0 @u1 @x2 @x3)
      (Tm_abs_98a38016c3802d695b086baee6336faa @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Class.Eq.Raw.eq_either @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Class.Eq.Raw.eq_either))
  :named equation_FStar.Class.Eq.Raw.eq_either))
; Equation for FStar.Class.Ord.Raw.ord_eq
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord_eq; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(6,9-6,15); use=FStar.Class.Ord.Raw.fst(6,9-6,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.Ord.Raw.ord_eq @u0 @x1 @x2)
     (FStar.Class.Ord.Raw.__proj__Mkord__item__super @u0 @x1 @x2))
    :pattern ((FStar.Class.Ord.Raw.ord_eq @u0 @x1 @x2))
    :qid equation_FStar.Class.Ord.Raw.ord_eq))
  :named equation_FStar.Class.Ord.Raw.ord_eq))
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
; interpretation_Tm_abs_98a38016c3802d695b086baee6336faa
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_either; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(58,4-61,19); use=FStar.Class.Eq.Raw.fst(58,4-61,19)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_98a38016c3802d695b086baee6336faa @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1)
     (let
       ((@lb8
         (FStar.Pervasives.Native.Mktuple2
          (U_max @u3 @u2)
          (U_max @u3 @u2)
          (FStar.Pervasives.either @u2 @u3 @x4 @x5)
          (FStar.Pervasives.either @u2 @u3 @x4 @x5)
          @x0
          @x1)))
      (ite
       (and
        (is-FStar.Pervasives.Inl (FStar.Pervasives.Native.Mktuple2_@_1 @lb8))
        (is-FStar.Pervasives.Inl (FStar.Pervasives.Native.Mktuple2_@_2 @lb8)))
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u2) @x4) @x6)
         (FStar.Pervasives.Inl_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb8)))
        (FStar.Pervasives.Inl_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb8)))
       (ite
        (and
         (is-FStar.Pervasives.Inr (FStar.Pervasives.Native.Mktuple2_@_1 @lb8))
         (is-FStar.Pervasives.Inr (FStar.Pervasives.Native.Mktuple2_@_2 @lb8)))
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.eq@tok @u3) @x5) @x7)
          (FStar.Pervasives.Inr_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb8)))
         (FStar.Pervasives.Inr_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb8)))
        (BoxBool false)))))
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_98a38016c3802d695b086baee6336faa @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1))
    :qid interpretation_Tm_abs_98a38016c3802d695b086baee6336faa))
  :named interpretation_Tm_abs_98a38016c3802d695b086baee6336faa))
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
; kinding_Tm_arrow_2210da704a263092dca4c4b60427aa12
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_either; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Class.Eq.Raw.fst(57,2-61,21)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_2210da704a263092dca4c4b60427aa12 @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_2210da704a263092dca4c4b60427aa12 @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_2210da704a263092dca4c4b60427aa12))
  :named kinding_Tm_arrow_2210da704a263092dca4c4b60427aa12))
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
;;; Fact-ids: Name FStar.Class.Ord.Raw.__proj__Mkord__item__super; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(9,2-9,7); use=FStar.Class.Ord.Raw.fsti(9,2-9,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.Ord.Raw.__proj__Mkord__item__super @u0 @x1 @x2)
     (FStar.Class.Ord.Raw.Mkord_@super @x2))
    :pattern ((FStar.Class.Ord.Raw.__proj__Mkord__item__super @u0 @x1 @x2))
    :qid proj_equation_FStar.Class.Ord.Raw.Mkord_@super))
  :named proj_equation_FStar.Class.Ord.Raw.Mkord_@super))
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
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_either; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(56,9-56,18); use=FStar.Class.Eq.Raw.fst(56,9-56,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Class.Eq.Raw.deq @u0 @x2))
      (HasType @x5 (FStar.Class.Eq.Raw.deq @u1 @x3)))
     (HasType
      (FStar.Class.Eq.Raw.eq_either @u0 @u1 @x2 @x3 @x4 @x5)
      (FStar.Class.Eq.Raw.deq (U_max @u1 @u0) (FStar.Pervasives.either @u0 @u1 @x2 @x3))))
    :pattern ((FStar.Class.Eq.Raw.eq_either @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Class.Eq.Raw.eq_either))
  :named typing_FStar.Class.Eq.Raw.eq_either))
; free var typing
;;; Fact-ids: Name FStar.Class.Ord.Raw.__proj__Mkord__item__super; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(9,2-9,7); use=FStar.Class.Ord.Raw.fsti(9,2-9,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Class.Ord.Raw.ord @u0 @x1)))
     (HasType
      (FStar.Class.Ord.Raw.__proj__Mkord__item__super @u0 @x1 @x2)
      (FStar.Class.Eq.Raw.deq @u0 @x1)))
    :pattern ((FStar.Class.Ord.Raw.__proj__Mkord__item__super @u0 @x1 @x2))
    :qid typing_FStar.Class.Ord.Raw.__proj__Mkord__item__super))
  :named typing_FStar.Class.Ord.Raw.__proj__Mkord__item__super))
; free var typing
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord_eq; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fst(6,9-6,15); use=FStar.Class.Ord.Raw.fst(6,9-6,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Class.Ord.Raw.ord @u0 @x1)))
     (HasType (FStar.Class.Ord.Raw.ord_eq @u0 @x1 @x2) (FStar.Class.Eq.Raw.deq @u0 @x1)))
    :pattern ((FStar.Class.Ord.Raw.ord_eq @u0 @x1 @x2))
    :qid typing_FStar.Class.Ord.Raw.ord_eq))
  :named typing_FStar.Class.Ord.Raw.ord_eq))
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
; typing_Tm_abs_98a38016c3802d695b086baee6336faa
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_either; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(58,4-61,19); use=FStar.Class.Eq.Raw.fst(58,4-61,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_98a38016c3802d695b086baee6336faa @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_2210da704a263092dca4c4b60427aa12 @u0 @u1 @x2 @x3))
    :pattern ((Tm_abs_98a38016c3802d695b086baee6336faa @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_98a38016c3802d695b086baee6336faa))
  :named typing_Tm_abs_98a38016c3802d695b086baee6336faa))
(push) ;; push{1
; universe local constant
(declare-fun uu___24 () Universe)
; universe local constant
(declare-fun uu___25 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (b: Type) (d1: FStar.Class.Ord.Raw.ord a) (d2: FStar.Class.Ord.Raw.ord b).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == FStar.Pervasives.either a b ==>
;     (forall (return_val: FStar.Class.Eq.Raw.deq (FStar.Pervasives.either a b)).
;         return_val ==
;         FStar.Class.Eq.Raw.eq_either (FStar.Class.Ord.Raw.ord_eq a d1)
;           (FStar.Class.Ord.Raw.ord_eq b d2) ==>
;         (forall (x: FStar.Pervasives.either a b) (y: FStar.Pervasives.either a b).
;             (* - Could not prove post-condition *)
;             forall (k: Prims.pure_post FStar.Order.order).
;               (forall (x: FStar.Order.order). {:pattern Prims.guard_free (k x)} k x) ==>
;               ~(Inl? (x, y)._1 && Inr? (x, y)._2) /\ ~(Inr? (x, y)._1 && Inl? (x, y)._2) /\
;               ~(Inl? (x, y)._1 && Inl? (x, y)._2) /\ ~(Inr? (x, y)._1 && Inr? (x, y)._2) ==>
;               Prims.l_False))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ord_either’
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
       (HasType @x0 (Tm_type uu___24))
       (HasType @x1 (Tm_type uu___25))
       (HasType @x2 (FStar.Class.Ord.Raw.ord uu___24 @x0))
       (HasType @x3 (FStar.Class.Ord.Raw.ord uu___25 @x1)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Class.Ord.Raw.fst(108,3-114,12)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type (U_max uu___24 uu___25)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Class.Ord.Raw.fst(108,3-114,12)
          (= @x4 (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Class.Ord.Raw.fst(108,3-114,12)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType
              @x5
              (FStar.Class.Eq.Raw.deq
               (U_max uu___24 uu___25)
               (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.Class.Ord.Raw.fst(108,3-114,12)
             (=
              @x5
              (FStar.Class.Eq.Raw.eq_either
               uu___24
               uu___25
               @x0
               @x1
               (FStar.Class.Ord.Raw.ord_eq uu___24 @x0 @x2)
               (FStar.Class.Ord.Raw.ord_eq uu___25 @x1 @x3))))
            ;; def=FStar.Class.Ord.Raw.fst(108,3-114,12); use=FStar.Class.Ord.Raw.fst(108,3-114,12)
            (forall ((@x6 Term) (@x7 Term))
             (! (implies
               (and
                (HasType @x6 (FStar.Pervasives.either uu___24 uu___25 @x0 @x1))
                (HasType @x7 (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)))
               ;; def=FStar.Class.Ord.Raw.fst(108,3-114,12); use=FStar.Class.Ord.Raw.fst(108,3-114,12)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 (Prims.pure_post U_zero FStar.Order.order))
                   ;; def=Prims.fst(368,29-368,90); use=FStar.Class.Ord.Raw.fst(109,21-113,35)
                   (forall ((@x9 Term))
                    (! ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(109,21-113,35)
                     (Valid
                      ;; def=Prims.fst(368,86-368,89); use=FStar.Class.Ord.Raw.fst(109,21-113,35)
                      (ApplyTT @x8 @x9))
                     :pattern ((ApplyTT @x8 @x9))
                     :qid @query.5))
                   ;; def=FStar.Class.Ord.Raw.fst(110,12-110,24); use=FStar.Class.Ord.Raw.fst(110,12-110,24)
                   (not
                    ;; def=FStar.Class.Ord.Raw.fst(110,12-110,24); use=FStar.Class.Ord.Raw.fst(110,12-110,24)
                    (and
                     (BoxBool_proj_0
                      (FStar.Pervasives.uu___is_Inl
                       uu___24
                       uu___25
                       @x0
                       @x1
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                        (U_max uu___24 uu___25)
                        (U_max uu___24 uu___25)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.Native.Mktuple2
                         (U_max uu___24 uu___25)
                         (U_max uu___24 uu___25)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         @x6
                         @x7))))
                     (BoxBool_proj_0
                      (FStar.Pervasives.uu___is_Inr
                       uu___24
                       uu___25
                       @x0
                       @x1
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                        (U_max uu___24 uu___25)
                        (U_max uu___24 uu___25)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.Native.Mktuple2
                         (U_max uu___24 uu___25)
                         (U_max uu___24 uu___25)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         @x6
                         @x7))))))
                   ;; def=FStar.Class.Ord.Raw.fst(111,12-111,24); use=FStar.Class.Ord.Raw.fst(111,12-111,24)
                   (not
                    ;; def=FStar.Class.Ord.Raw.fst(111,12-111,24); use=FStar.Class.Ord.Raw.fst(111,12-111,24)
                    (and
                     (BoxBool_proj_0
                      (FStar.Pervasives.uu___is_Inr
                       uu___24
                       uu___25
                       @x0
                       @x1
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                        (U_max uu___24 uu___25)
                        (U_max uu___24 uu___25)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.Native.Mktuple2
                         (U_max uu___24 uu___25)
                         (U_max uu___24 uu___25)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         @x6
                         @x7))))
                     (BoxBool_proj_0
                      (FStar.Pervasives.uu___is_Inl
                       uu___24
                       uu___25
                       @x0
                       @x1
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                        (U_max uu___24 uu___25)
                        (U_max uu___24 uu___25)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.Native.Mktuple2
                         (U_max uu___24 uu___25)
                         (U_max uu___24 uu___25)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         @x6
                         @x7))))))
                   ;; def=FStar.Class.Ord.Raw.fst(112,12-112,24); use=FStar.Class.Ord.Raw.fst(112,12-112,24)
                   (not
                    ;; def=FStar.Class.Ord.Raw.fst(112,12-112,24); use=FStar.Class.Ord.Raw.fst(112,12-112,24)
                    (and
                     (BoxBool_proj_0
                      (FStar.Pervasives.uu___is_Inl
                       uu___24
                       uu___25
                       @x0
                       @x1
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                        (U_max uu___24 uu___25)
                        (U_max uu___24 uu___25)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.Native.Mktuple2
                         (U_max uu___24 uu___25)
                         (U_max uu___24 uu___25)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         @x6
                         @x7))))
                     (BoxBool_proj_0
                      (FStar.Pervasives.uu___is_Inl
                       uu___24
                       uu___25
                       @x0
                       @x1
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                        (U_max uu___24 uu___25)
                        (U_max uu___24 uu___25)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.Native.Mktuple2
                         (U_max uu___24 uu___25)
                         (U_max uu___24 uu___25)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         @x6
                         @x7))))))
                   ;; def=FStar.Class.Ord.Raw.fst(113,12-113,24); use=FStar.Class.Ord.Raw.fst(113,12-113,24)
                   (not
                    ;; def=FStar.Class.Ord.Raw.fst(113,12-113,24); use=FStar.Class.Ord.Raw.fst(113,12-113,24)
                    (and
                     (BoxBool_proj_0
                      (FStar.Pervasives.uu___is_Inr
                       uu___24
                       uu___25
                       @x0
                       @x1
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                        (U_max uu___24 uu___25)
                        (U_max uu___24 uu___25)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.Native.Mktuple2
                         (U_max uu___24 uu___25)
                         (U_max uu___24 uu___25)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         @x6
                         @x7))))
                     (BoxBool_proj_0
                      (FStar.Pervasives.uu___is_Inr
                       uu___24
                       uu___25
                       @x0
                       @x1
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                        (U_max uu___24 uu___25)
                        (U_max uu___24 uu___25)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                        (FStar.Pervasives.Native.Mktuple2
                         (U_max uu___24 uu___25)
                         (U_max uu___24 uu___25)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         (FStar.Pervasives.either uu___24 uu___25 @x0 @x1)
                         @x6
                         @x7)))))))
                  label_1)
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

; QUERY ID: (FStar.Class.Ord.Raw.ord_either, 1)
; STATUS: unsat
