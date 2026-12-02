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
(set-option :smt.arith.nl false)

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
(declare-fun
 FStar.Pervasives.Native.Mktuple3
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_c (Term) Term)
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
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple3 (Universe Universe Universe Term Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple3@tok (Universe Universe Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Stubs.Reflection.Types.fv () Term)
(declare-fun FStar.Stubs.Reflection.Types.term () Term)
(declare-fun FStar.Stubs.Reflection.Types.universe () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Equality () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.Q_Equality
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Equality@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Explicit () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.Q_Explicit
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Implicit () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.Q_Implicit
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Meta (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.aqualv () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.argv () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.universes () Term)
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
(declare-fun Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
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
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Pulse.Simplify.thua_t () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
(define-fun is-FStar.Pervasives.Native.Mktuple3 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 153)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple3
    (FStar.Pervasives.Native.Mktuple3_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_3 __@x0)))))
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
(define-fun is-FStar.Stubs.Reflection.V2.Data.Q_Equality ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 261) (= __@x0 FStar.Stubs.Reflection.V2.Data.Q_Equality)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Q_Explicit ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 259) (= __@x0 FStar.Stubs.Reflection.V2.Data.Q_Explicit)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Q_Implicit ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 257) (= __@x0 FStar.Stubs.Reflection.V2.Data.Q_Implicit)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Q_Meta ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 263)
  (= __@x0 (FStar.Stubs.Reflection.V2.Data.Q_Meta (FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0 __@x0)))))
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
; Assumption: FStar.Pervasives.Native.tuple3__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (forall ((@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (Tm_type @u2))
        (Valid (Prims.hasEq @u0 @x3))
        (Valid (Prims.hasEq @u1 @x4))
        (Valid (Prims.hasEq @u2 @x5)))
       (Valid
        (Prims.hasEq
         (U_max (U_max @u0 @u2) @u1)
         (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))))
      :pattern
       ((Prims.hasEq
         (U_max (U_max @u0 @u2) @u1)
         (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
      :qid assumption_FStar.Pervasives.Native.tuple3__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple3__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple3__uu___haseq))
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
; Constructor base
;;; Fact-ids: Name FStar.Tactics.V2.Derived.Goal_not_trivial; Namespace FStar.Tactics.V2.Derived
(assert
 (! (implies
   (is-FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial)
   (= FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial@base))
  :named constructor_base_FStar.Tactics.V2.Derived.Goal_not_trivial))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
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
   (! (= 153 (Term_constr_id (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple3))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple3))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 146 (Term_constr_id (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple3))
  :named constructor_distinct_FStar.Pervasives.Native.tuple3))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 116 (Term_constr_id FStar.Stubs.Reflection.Types.fv))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.fv))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 110 (Term_constr_id FStar.Stubs.Reflection.Types.term))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.term))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 137 (Term_constr_id FStar.Stubs.Reflection.Types.universe))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.universe))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 261 (Term_constr_id FStar.Stubs.Reflection.V2.Data.Q_Equality))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Equality))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 259 (Term_constr_id FStar.Stubs.Reflection.V2.Data.Q_Explicit))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Explicit))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 257 (Term_constr_id FStar.Stubs.Reflection.V2.Data.Q_Implicit))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Implicit))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@x0 Term))
   (! (= 263 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Q_Meta @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Q_Meta @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Meta))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Meta))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 251 (Term_constr_id FStar.Stubs.Reflection.V2.Data.aqualv))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.aqualv))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (Tm_type @u2))
      (HasTypeFuel @u0 @x12 (Tm_type @u3))
      (HasTypeFuel @u0 @x7 @x10)
      (HasTypeFuel @u0 @x8 @x11)
      (HasTypeFuel @u0 @x9 @x12)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple3))
  :named data_elim_FStar.Pervasives.Native.Mktuple3))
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
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
      FStar.Stubs.Reflection.V2.Data.aqualv)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Q_Meta))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Q_Meta))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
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
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x5 (Tm_type @u2))
      (HasTypeFuel @u0 @x6 (Tm_type @u3))
      (HasTypeFuel @u0 @x7 @x4)
      (HasTypeFuel @u0 @x8 @x5)
      (HasTypeFuel @u0 @x9 @x6))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple3@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple3@tok))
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
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(80,4-80,14); use=FStar.Stubs.Reflection.V2.Data.fsti(80,4-80,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Stubs.Reflection.V2.Data.Q_Equality
     FStar.Stubs.Reflection.V2.Data.aqualv)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Stubs.Reflection.V2.Data.Q_Equality
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Equality@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Equality@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14); use=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Stubs.Reflection.V2.Data.Q_Explicit
     FStar.Stubs.Reflection.V2.Data.aqualv)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Stubs.Reflection.V2.Data.Q_Explicit
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(78,4-78,14); use=FStar.Stubs.Reflection.V2.Data.fsti(78,4-78,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Stubs.Reflection.V2.Data.Q_Implicit
     FStar.Stubs.Reflection.V2.Data.aqualv)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Stubs.Reflection.V2.Data.Q_Implicit
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
      FStar.Stubs.Reflection.V2.Data.aqualv))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Meta@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Meta@tok))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.Q_Equality@tok FStar.Stubs.Reflection.V2.Data.Q_Equality)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.Q_Equality@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok FStar.Stubs.Reflection.V2.Data.Q_Explicit)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok FStar.Stubs.Reflection.V2.Data.Q_Implicit)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok))
; Equation for FStar.Stubs.Reflection.V2.Data.argv
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.argv; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.argv
   (FStar.Pervasives.Native.tuple2
    U_zero
    U_zero
    FStar.Stubs.Reflection.Types.term
    FStar.Stubs.Reflection.V2.Data.aqualv))
  :named equation_FStar.Stubs.Reflection.V2.Data.argv))
; Equation for FStar.Stubs.Reflection.V2.Data.universes
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.universes
   (Prims.list U_zero FStar.Stubs.Reflection.Types.universe))
  :named equation_FStar.Stubs.Reflection.V2.Data.universes))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Pulse.Simplify.thua_t
;;; Fact-ids: Name Pulse.Simplify.thua_t; Namespace Pulse.Simplify
(assert
 (! (=
   Pulse.Simplify.thua_t
   (FStar.Pervasives.Native.tuple2
    U_zero
    U_zero
    FStar.Stubs.Reflection.Types.term
    (FStar.Pervasives.Native.option
     U_zero
     (FStar.Pervasives.Native.tuple3
      U_zero
      U_zero
      U_zero
      FStar.Stubs.Reflection.Types.fv
      FStar.Stubs.Reflection.V2.Data.universes
      (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv)))))
  :named equation_Pulse.Simplify.thua_t))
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
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (= 147 (Term_constr_id (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2)))
    :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
    :qid fresh_token_FStar.Pervasives.Native.tuple3@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple3@tok))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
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
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple3 @u2 @u3 @u4 @x5 @x6 @x7))
     (and
      (is-FStar.Pervasives.Native.Mktuple3 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple3_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple3_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple3_@2 @x1))
      (= @x5 (FStar.Pervasives.Native.Mktuple3_@_a @x1))
      (= @x6 (FStar.Pervasives.Native.Mktuple3_@_b @x1))
      (= @x7 (FStar.Pervasives.Native.Mktuple3_@_c @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple3 @u2 @u3 @u4 @x5 @x6 @x7)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple3))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple3))
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(77,5-77,11); use=FStar.Stubs.Reflection.V2.Data.fsti(77,5-77,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.aqualv)
     (or
      (is-FStar.Stubs.Reflection.V2.Data.Q_Implicit @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Q_Explicit @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Q_Equality @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.aqualv))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.aqualv))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.fv (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.fv))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.term))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.universe))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.argv; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.argv (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.argv))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.universes (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.universes))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Pulse.Simplify.thua_t; Namespace Pulse.Simplify
(assert
 (! (HasType Pulse.Simplify.thua_t (Tm_type U_zero))
  :named function_token_typing_Pulse.Simplify.thua_t))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
     :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.1))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.2))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and (HasType @x3 (Tm_type @u0)) (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
      (HasType
       (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.3)))
  :named kinding_FStar.Pervasives.Native.tuple3@tok))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.aqualv (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.aqualv@tok))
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
;;; Fact-ids: Name Pulse.Show.tac_showable; Namespace Pulse.Show; Name Pulse.Show.Mktac_showable; Namespace Pulse.Show
(assert
 (! ;; def=Pulse.Show.fsti(24,20-25,24); use=Pulse.Show.fsti(25,9-25,24)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Show.fsti(24,20-25,24); use=Pulse.Show.fsti(25,9-25,24)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310))
  :named non_total_function_typing_Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@0
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u2)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_3
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_a
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_b
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_c
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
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
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0 (FStar.Stubs.Reflection.V2.Data.Q_Meta @x0)) @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Q_Meta @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0))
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
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple3))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple3))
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
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
      FStar.Stubs.Reflection.V2.Data.aqualv)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Q_Meta))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Q_Meta))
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
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4) @x5)
     (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4) @x5))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid token_correspondence_FStar.Pervasives.Native.tuple3@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple3@tok))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.fv (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.fv))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.term))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.universe))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.argv; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.argv (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.argv))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.universes (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.universes))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Pulse.Simplify.thua_t; Namespace Pulse.Simplify
(assert
 (! (HasType Pulse.Simplify.thua_t (Tm_type U_zero)) :named typing_Pulse.Simplify.thua_t))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.Q_Equality@tok FStar.Stubs.Reflection.V2.Data.aqualv)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.Q_Equality@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok FStar.Stubs.Reflection.V2.Data.aqualv)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok FStar.Stubs.Reflection.V2.Data.aqualv)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: thua_t -> prop
(declare-fun Tm_arrow_d79425371064aefe8d4b8911204776f8 () Term)
; kinding_Tm_arrow_d79425371064aefe8d4b8911204776f8
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_d79425371064aefe8d4b8911204776f8 (Tm_type U_zero))
  :named kinding_Tm_arrow_d79425371064aefe8d4b8911204776f8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(49,34-49,40); use=Pulse.Simplify.fst(50,2-63,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_d79425371064aefe8d4b8911204776f8)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_d79425371064aefe8d4b8911204776f8))
    :qid Pulse.Simplify_pre_typing_Tm_arrow_d79425371064aefe8d4b8911204776f8))
  :named Pulse.Simplify_pre_typing_Tm_arrow_d79425371064aefe8d4b8911204776f8))
; interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(49,34-49,40); use=Pulse.Simplify.fst(50,2-63,15)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_d79425371064aefe8d4b8911204776f8)
     (and
      ;; def=Pulse.Simplify.fst(49,34-49,40); use=Pulse.Simplify.fst(50,2-63,15)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Pulse.Simplify.thua_t) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Simplify_interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_d79425371064aefe8d4b8911204776f8))
    :qid Pulse.Simplify_interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8))
  :named Pulse.Simplify_interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8))





; _: option (term & term) -> prop
(declare-fun Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba () Term)
; kinding_Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba (Tm_type U_zero))
  :named kinding_Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(11,31-11,53); use=Pulse.Simplify.fst(50,2-63,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba))
    :qid Pulse.Simplify_pre_typing_Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba))
  :named Pulse.Simplify_pre_typing_Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba))
; interpretation_Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(11,31-11,53); use=Pulse.Simplify.fst(50,2-63,15)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba)
     (and
      ;; def=Pulse.Simplify.fst(11,31-11,53); use=Pulse.Simplify.fst(50,2-63,15)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.Pervasives.Native.option
           U_zero
           (FStar.Pervasives.Native.tuple2
            U_zero
            U_zero
            FStar.Stubs.Reflection.Types.term
            FStar.Stubs.Reflection.Types.term)))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Simplify_interpretation_Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba))
    :qid Pulse.Simplify_interpretation_Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba))
  :named Pulse.Simplify_interpretation_Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba))









; Encoding query formula : forall (t: Pulse.Simplify.thua_t).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;     (forall (r: Pulse.Simplify.thua_t). p r) ==>
;     (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;         (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term)
;             (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;             (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;             (~(Some? r) /\ ~(None? r) ==> Prims.l_False) /\
;             (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                 (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;                 (Some? r ==>
;                   (forall (x: FStar.Stubs.Reflection.Types.term)
;                       (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                       (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;                       r == FStar.Pervasives.Native.Some x ==>
;                       (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                           (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;                           (forall (k:
;                               (
;                                     _:
;                                       FStar.Pervasives.Native.option (FStar.Stubs.Reflection.Types.term &
;                                           FStar.Stubs.Reflection.Types.term)
;                                   -> Prims.prop)).
;                               (forall (r:
;                                   FStar.Pervasives.Native.option (FStar.Stubs.Reflection.Types.term &
;                                       FStar.Stubs.Reflection.Types.term)).
;                                   {:pattern Prims.guard_free (k r)}
;                                   (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                                       (forall (r: Pulse.Simplify.thua_t).
;                                           {:pattern Prims.guard_free (k r)}
;                                           k r) ==>
;                                       ~(Some? r) /\ ~(None? r) ==> Prims.l_False) ==>
;                                   k r) ==>
;                               (forall (r: Pulse.Simplify.thua_t)
;                                   (r:
;                                   FStar.Pervasives.Native.option (FStar.Stubs.Reflection.Types.term &
;                                       FStar.Stubs.Reflection.Types.term)).
;                                   k r))))) /\
;                 (~(Some? r) ==>
;                   (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                       (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;                       r == FStar.Pervasives.Native.None ==>
;                       (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                           (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;                           (forall (r:
;                               FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term)
;                               (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                               (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)}
;                                   k r) ==>
;                               (~(Some? r) /\ ~(None? r) ==> Prims.l_False) /\
;                               (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                                   (forall (r: Pulse.Simplify.thua_t).
;                                       {:pattern Prims.guard_free (k r)}
;                                       k r) ==>
;                                   Some? r ==>
;                                   (forall (x: FStar.Stubs.Reflection.Types.term)
;                                       (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                                       (forall (r: Pulse.Simplify.thua_t).
;                                           {:pattern Prims.guard_free (k r)}
;                                           k r) ==>
;                                       r == FStar.Pervasives.Native.Some x ==>
;                                       (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                                           (forall (r: Pulse.Simplify.thua_t).
;                                               {:pattern Prims.guard_free (k r)}
;                                               k r) ==>
;                                           (forall (k:
;                                               (
;                                                     _:
;                                                       FStar.Pervasives.Native.option (FStar.Stubs.Reflection.Types.term &
;                                                           FStar.Stubs.Reflection.Types.term)
;                                                   -> Prims.prop)).
;                                               (forall (r:
;                                                   FStar.Pervasives.Native.option (FStar.Stubs.Reflection.Types.term &
;                                                       FStar.Stubs.Reflection.Types.term)).
;                                                   {:pattern Prims.guard_free (k r)}
;                                                   (forall (k:
;                                                       (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                                                       (forall (r: Pulse.Simplify.thua_t).
;                                                           {:pattern Prims.guard_free (k r)}
;                                                           k r) ==>
;                                                       ~(Some? r) /\ ~(None? r) ==> Prims.l_False) ==>
;                                                   k r) ==>
;                                               (forall (r: Pulse.Simplify.thua_t)
;                                                   (r:
;                                                   FStar.Pervasives.Native.option (FStar.Stubs.Reflection.Types.term &
;                                                       FStar.Stubs.Reflection.Types.term)).
;                                                   k r))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let simpl_list’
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
      (HasType @x0 Pulse.Simplify.thua_t)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_d79425371064aefe8d4b8911204776f8)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(50,2-63,15)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Pulse.Simplify.thua_t))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(50,2-63,15)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(50,2-63,15)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(50,2-63,15)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(50,2-63,15)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_d79425371064aefe8d4b8911204776f8)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(50,2-63,15)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(50,8-50,22)
            (forall ((@x3 Term))
             (! (implies
               (HasType
                @x3
                (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(50,2-63,15)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7)))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Simplify.fst(50,2-63,15)
                  (and
                   (implies
                    ;; def=Pulse.Simplify.fst(50,8-50,24); use=Pulse.Simplify.fst(50,8-50,24)
                    (and
                     ;; def=Pulse.Simplify.fst(50,8-50,24); use=Pulse.Simplify.fst(50,8-50,24)
                     (not
                      ;; def=Pulse.Simplify.fst(50,8-50,24); use=Pulse.Simplify.fst(50,8-50,24)
                      (BoxBool_proj_0
                       (FStar.Pervasives.Native.uu___is_Some
                        U_zero
                        FStar.Stubs.Reflection.Types.term
                        @x3)))
                     ;; def=Pulse.Simplify.fst(50,8-50,24); use=Pulse.Simplify.fst(50,8-50,24)
                     (not
                      ;; def=Pulse.Simplify.fst(50,8-50,24); use=Pulse.Simplify.fst(50,8-50,24)
                      (BoxBool_proj_0
                       (FStar.Pervasives.Native.uu___is_None
                        U_zero
                        FStar.Stubs.Reflection.Types.term
                        @x3))))
                    label_2)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(50,2-63,15)
                       (forall ((@x6 Term))
                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                          (ApplyTT @x5 @x6))
                         :pattern ((ApplyTT @x5 @x6))
                         :qid @query.9)))
                      ;; def=FStar.Tactics.Effect.fsti(73,16-74,40); use=Pulse.Simplify.fst(50,2-63,15)
                      (and
                       (implies
                        ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.Simplify.fst(50,2-63,15)
                        (BoxBool_proj_0
                         (FStar.Pervasives.Native.uu___is_Some
                          U_zero
                          FStar.Stubs.Reflection.Types.term
                          @x3))
                        ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Simplify.fst(50,2-63,15)
                        (forall ((@x6 Term))
                         (! (implies
                           (HasType @x6 FStar.Stubs.Reflection.Types.term)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                               ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(50,2-63,15)
                               (forall ((@x8 Term))
                                (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                 (Valid
                                  ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                  (ApplyTT @x7 @x8))
                                 :pattern ((ApplyTT @x7 @x8))
                                 :qid @query.12))
                               ;; def=Pulse.Simplify.fst(50,8-51,10); use=Pulse.Simplify.fst(50,8-51,10)
                               (=
                                @x3
                                (FStar.Pervasives.Native.Some
                                 U_zero
                                 FStar.Stubs.Reflection.Types.term
                                 @x6)))
                              (forall ((@x8 Term))
                               (! (implies
                                 (and
                                  (HasType @x8 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                                  ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(50,2-63,15)
                                  (forall ((@x9 Term))
                                   (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                    (Valid
                                     ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                     (ApplyTT @x8 @x9))
                                    :pattern ((ApplyTT @x8 @x9))
                                    :qid @query.14)))
                                 ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=Pulse.Simplify.fst(50,2-63,15)
                                 (forall ((@x9 Term))
                                  (! (implies
                                    (and
                                     (HasType @x9 Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba)
                                     ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=Pulse.Simplify.fst(50,2-63,15)
                                     (forall ((@x10 Term))
                                      (! (implies
                                        (forall ((@x11 Term))
                                         (! (implies
                                           (and
                                            (HasType @x11 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                                            ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(50,2-63,15)
                                            (forall ((@x12 Term))
                                             (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                              (Valid
                                               ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                               (ApplyTT @x11 @x12))
                                              :pattern ((ApplyTT @x11 @x12))
                                              :qid @query.18))
                                            ;; def=Pulse.Simplify.fst(52,16-52,32); use=Pulse.Simplify.fst(52,16-52,32)
                                            (not
                                             ;; def=Pulse.Simplify.fst(52,16-52,32); use=Pulse.Simplify.fst(52,16-52,32)
                                             (BoxBool_proj_0
                                              (FStar.Pervasives.Native.uu___is_Some
                                               U_zero
                                               (FStar.Pervasives.Native.tuple2
                                                U_zero
                                                U_zero
                                                FStar.Stubs.Reflection.Types.term
                                                FStar.Stubs.Reflection.Types.term)
                                               @x10)))
                                            ;; def=Pulse.Simplify.fst(52,16-52,32); use=Pulse.Simplify.fst(52,16-52,32)
                                            (not
                                             ;; def=Pulse.Simplify.fst(52,16-52,32); use=Pulse.Simplify.fst(52,16-52,32)
                                             (BoxBool_proj_0
                                              (FStar.Pervasives.Native.uu___is_None
                                               U_zero
                                               (FStar.Pervasives.Native.tuple2
                                                U_zero
                                                U_zero
                                                FStar.Stubs.Reflection.Types.term
                                                FStar.Stubs.Reflection.Types.term)
                                               @x10))))
                                           label_3)
                                          :qid @query.17))
                                        ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                        (Valid
                                         ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                         (ApplyTT @x9 @x10)))
                                       :weight 0
                                       :pattern ((ApplyTT @x9 @x10))
                                       :qid @query.16)))
                                    ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(52,25-52,29)
                                    (forall ((@x10 Term))
                                     (! (implies
                                       (HasType @x10 Pulse.Simplify.thua_t)
                                       ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(52,16-52,23)
                                       (forall ((@x11 Term))
                                        (! (implies
                                          (HasType
                                           @x11
                                           (FStar.Pervasives.Native.option
                                            U_zero
                                            (FStar.Pervasives.Native.tuple2
                                             U_zero
                                             U_zero
                                             FStar.Stubs.Reflection.Types.term
                                             FStar.Stubs.Reflection.Types.term)))
                                          ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(52,16-52,23)
                                          (Valid
                                           ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(52,16-52,23)
                                           (ApplyTT @x9 @x11)))
                                         :qid @query.20)))
                                      :qid @query.19)))
                                   :qid @query.15)))
                                :qid @query.13)))
                             :qid @query.11)))
                          :qid @query.10)))
                       (implies
                        ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=Pulse.Simplify.fst(50,2-63,15)
                        (not
                         ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.Simplify.fst(50,2-63,15)
                         (BoxBool_proj_0
                          (FStar.Pervasives.Native.uu___is_Some
                           U_zero
                           FStar.Stubs.Reflection.Types.term
                           @x3)))
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                            ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(50,2-63,15)
                            (forall ((@x7 Term))
                             (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                              (Valid
                               ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                               (ApplyTT @x6 @x7))
                              :pattern ((ApplyTT @x6 @x7))
                              :qid @query.22))
                            ;; def=Pulse.Simplify.fst(50,8-56,8); use=Pulse.Simplify.fst(50,8-56,8)
                            (=
                             @x3
                             (FStar.Pervasives.Native.None U_zero FStar.Stubs.Reflection.Types.term)))
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                               ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(50,2-63,15)
                               (forall ((@x8 Term))
                                (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                 (Valid
                                  ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                  (ApplyTT @x7 @x8))
                                 :pattern ((ApplyTT @x7 @x8))
                                 :qid @query.24)))
                              ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(57,10-57,24)
                              (forall ((@x8 Term))
                               (! (implies
                                 (HasType
                                  @x8
                                  (FStar.Pervasives.Native.option
                                   U_zero
                                   FStar.Stubs.Reflection.Types.term))
                                 (forall ((@x9 Term))
                                  (! (implies
                                    (and
                                     (HasType @x9 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                                     ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(50,2-63,15)
                                     (forall ((@x10 Term))
                                      (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                       (Valid
                                        ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                        (ApplyTT @x9 @x10))
                                       :pattern ((ApplyTT @x9 @x10))
                                       :qid @query.27)))
                                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Simplify.fst(50,2-63,15)
                                    (and
                                     (implies
                                      ;; def=Pulse.Simplify.fst(57,10-57,26); use=Pulse.Simplify.fst(57,10-57,26)
                                      (and
                                       ;; def=Pulse.Simplify.fst(57,10-57,26); use=Pulse.Simplify.fst(57,10-57,26)
                                       (not
                                        ;; def=Pulse.Simplify.fst(57,10-57,26); use=Pulse.Simplify.fst(57,10-57,26)
                                        (BoxBool_proj_0
                                         (FStar.Pervasives.Native.uu___is_Some
                                          U_zero
                                          FStar.Stubs.Reflection.Types.term
                                          @x8)))
                                       ;; def=Pulse.Simplify.fst(57,10-57,26); use=Pulse.Simplify.fst(57,10-57,26)
                                       (not
                                        ;; def=Pulse.Simplify.fst(57,10-57,26); use=Pulse.Simplify.fst(57,10-57,26)
                                        (BoxBool_proj_0
                                         (FStar.Pervasives.Native.uu___is_None
                                          U_zero
                                          FStar.Stubs.Reflection.Types.term
                                          @x8))))
                                      label_4)
                                     (forall ((@x10 Term))
                                      (! (implies
                                        (and
                                         (HasType @x10 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                                         ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(50,2-63,15)
                                         (forall ((@x11 Term))
                                          (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                           (Valid
                                            ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                            (ApplyTT @x10 @x11))
                                           :pattern ((ApplyTT @x10 @x11))
                                           :qid @query.29))
                                         ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.Simplify.fst(50,2-63,15)
                                         (BoxBool_proj_0
                                          (FStar.Pervasives.Native.uu___is_Some
                                           U_zero
                                           FStar.Stubs.Reflection.Types.term
                                           @x8)))
                                        ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Simplify.fst(50,2-63,15)
                                        (forall ((@x11 Term))
                                         (! (implies
                                           (HasType @x11 FStar.Stubs.Reflection.Types.term)
                                           (forall ((@x12 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x12
                                                Tm_arrow_d79425371064aefe8d4b8911204776f8)
                                               ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(50,2-63,15)
                                               (forall ((@x13 Term))
                                                (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                                 (Valid
                                                  ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                                  (ApplyTT @x12 @x13))
                                                 :pattern ((ApplyTT @x12 @x13))
                                                 :qid @query.32))
                                               ;; def=Pulse.Simplify.fst(57,10-58,12); use=Pulse.Simplify.fst(57,10-58,12)
                                               (=
                                                @x8
                                                (FStar.Pervasives.Native.Some
                                                 U_zero
                                                 FStar.Stubs.Reflection.Types.term
                                                 @x11)))
                                              (forall ((@x13 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x13
                                                   Tm_arrow_d79425371064aefe8d4b8911204776f8)
                                                  ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(50,2-63,15)
                                                  (forall ((@x14 Term))
                                                   (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                                    (Valid
                                                     ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                                     (ApplyTT @x13 @x14))
                                                    :pattern ((ApplyTT @x13 @x14))
                                                    :qid @query.34)))
                                                 ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=Pulse.Simplify.fst(50,2-63,15)
                                                 (forall ((@x14 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType
                                                      @x14
                                                      Tm_arrow_0c0834381b00f2f4c142a2ed187e52ba)
                                                     ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=Pulse.Simplify.fst(50,2-63,15)
                                                     (forall ((@x15 Term))
                                                      (! (implies
                                                        (forall ((@x16 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType
                                                             @x16
                                                             Tm_arrow_d79425371064aefe8d4b8911204776f8)
                                                            ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(50,2-63,15)
                                                            (forall ((@x17 Term))
                                                             (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                                              (Valid
                                                               ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                                               (ApplyTT @x16 @x17))
                                                              :pattern ((ApplyTT @x16 @x17))
                                                              :qid @query.38))
                                                            ;; def=Pulse.Simplify.fst(59,18-59,34); use=Pulse.Simplify.fst(59,18-59,34)
                                                            (not
                                                             ;; def=Pulse.Simplify.fst(59,18-59,34); use=Pulse.Simplify.fst(59,18-59,34)
                                                             (BoxBool_proj_0
                                                              (FStar.Pervasives.Native.uu___is_Some
                                                               U_zero
                                                               (FStar.Pervasives.Native.tuple2
                                                                U_zero
                                                                U_zero
                                                                FStar.Stubs.Reflection.Types.term
                                                                FStar.Stubs.Reflection.Types.term)
                                                               @x15)))
                                                            ;; def=Pulse.Simplify.fst(59,18-59,34); use=Pulse.Simplify.fst(59,18-59,34)
                                                            (not
                                                             ;; def=Pulse.Simplify.fst(59,18-59,34); use=Pulse.Simplify.fst(59,18-59,34)
                                                             (BoxBool_proj_0
                                                              (FStar.Pervasives.Native.uu___is_None
                                                               U_zero
                                                               (FStar.Pervasives.Native.tuple2
                                                                U_zero
                                                                U_zero
                                                                FStar.Stubs.Reflection.Types.term
                                                                FStar.Stubs.Reflection.Types.term)
                                                               @x15))))
                                                           label_5)
                                                          :qid @query.37))
                                                        ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                                        (Valid
                                                         ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(50,2-63,15)
                                                         (ApplyTT @x14 @x15)))
                                                       :weight 0
                                                       :pattern ((ApplyTT @x14 @x15))
                                                       :qid @query.36)))
                                                    ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(59,27-59,31)
                                                    (forall ((@x15 Term))
                                                     (! (implies
                                                       (HasType @x15 Pulse.Simplify.thua_t)
                                                       ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(59,18-59,25)
                                                       (forall ((@x16 Term))
                                                        (! (implies
                                                          (HasType
                                                           @x16
                                                           (FStar.Pervasives.Native.option
                                                            U_zero
                                                            (FStar.Pervasives.Native.tuple2
                                                             U_zero
                                                             U_zero
                                                             FStar.Stubs.Reflection.Types.term
                                                             FStar.Stubs.Reflection.Types.term)))
                                                          ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(59,18-59,25)
                                                          (Valid
                                                           ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(59,18-59,25)
                                                           (ApplyTT @x14 @x16)))
                                                         :qid @query.40)))
                                                      :qid @query.39)))
                                                   :qid @query.35)))
                                                :qid @query.33)))
                                             :qid @query.31)))
                                          :qid @query.30)))
                                       :qid @query.28))))
                                   :qid @query.26)))
                                :qid @query.25)))
                             :qid @query.23)))
                          :qid @query.21)))))
                     :qid @query.8))))
                 :qid @query.6)))
              :qid @query.5)))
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

; QUERY ID: (Pulse.Simplify.simpl_list, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: thua_t -> prop
(declare-fun Tm_arrow_d79425371064aefe8d4b8911204776f8 () Term)
; kinding_Tm_arrow_d79425371064aefe8d4b8911204776f8
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_d79425371064aefe8d4b8911204776f8 (Tm_type U_zero))
  :named kinding_Tm_arrow_d79425371064aefe8d4b8911204776f8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(89,36-89,42); use=Pulse.Simplify.fst(90,2-95,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_d79425371064aefe8d4b8911204776f8)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_d79425371064aefe8d4b8911204776f8))
    :qid Pulse.Simplify_pre_typing_Tm_arrow_d79425371064aefe8d4b8911204776f8))
  :named Pulse.Simplify_pre_typing_Tm_arrow_d79425371064aefe8d4b8911204776f8))
; interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(89,36-89,42); use=Pulse.Simplify.fst(90,2-95,13)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_d79425371064aefe8d4b8911204776f8)
     (and
      ;; def=Pulse.Simplify.fst(89,36-89,42); use=Pulse.Simplify.fst(90,2-95,13)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Pulse.Simplify.thua_t) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Simplify_interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_d79425371064aefe8d4b8911204776f8))
    :qid Pulse.Simplify_interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8))
  :named Pulse.Simplify_interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8))





; _: option term -> prop
(declare-fun Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564 () Term)
; kinding_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564 (Tm_type U_zero))
  :named kinding_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(65,31-65,44); use=Pulse.Simplify.fst(90,2-95,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
    :qid Pulse.Simplify_pre_typing_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
  :named Pulse.Simplify_pre_typing_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
; interpretation_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(65,31-65,44); use=Pulse.Simplify.fst(90,2-95,13)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
     (and
      ;; def=Pulse.Simplify.fst(65,31-65,44); use=Pulse.Simplify.fst(90,2-95,13)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Simplify_interpretation_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
    :qid Pulse.Simplify_interpretation_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
  :named Pulse.Simplify_interpretation_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))

; Encoding query formula : forall (t: Pulse.Simplify.thua_t).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;     (forall (r: Pulse.Simplify.thua_t). p r) ==>
;     (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;         (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term)
;             (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;             (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;             (~(Some? r) /\ ~(None? r) ==> Prims.l_False) /\
;             (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                 (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;                 Some? r ==>
;                 (forall (x: FStar.Stubs.Reflection.Types.term)
;                     (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                     (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;                     r == FStar.Pervasives.Native.Some x ==>
;                     (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                         (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;                         (forall (k:
;                             (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                                 -> Prims.prop)).
;                             (forall (r:
;                                 FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                                 {:pattern Prims.guard_free (k r)}
;                                 (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                                     (forall (r: Pulse.Simplify.thua_t).
;                                         {:pattern Prims.guard_free (k r)}
;                                         k r) ==>
;                                     ~(Some? r) /\ ~(None? r) ==> Prims.l_False) ==>
;                                 k r) ==>
;                             (forall (r: Pulse.Simplify.thua_t)
;                                 (r:
;                                 FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                                 k r)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let simpl_option’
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
      (HasType @x0 Pulse.Simplify.thua_t)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_d79425371064aefe8d4b8911204776f8)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(90,2-95,13)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Pulse.Simplify.thua_t))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(90,2-95,13)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(90,2-95,13)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(90,2-95,13)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(90,2-95,13)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_d79425371064aefe8d4b8911204776f8)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(90,2-95,13)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(90,8-90,17)
            (forall ((@x3 Term))
             (! (implies
               (HasType
                @x3
                (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(90,2-95,13)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7)))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Simplify.fst(90,2-95,13)
                  (and
                   (implies
                    ;; def=Pulse.Simplify.fst(90,8-90,19); use=Pulse.Simplify.fst(90,8-90,19)
                    (and
                     ;; def=Pulse.Simplify.fst(90,8-90,19); use=Pulse.Simplify.fst(90,8-90,19)
                     (not
                      ;; def=Pulse.Simplify.fst(90,8-90,19); use=Pulse.Simplify.fst(90,8-90,19)
                      (BoxBool_proj_0
                       (FStar.Pervasives.Native.uu___is_Some
                        U_zero
                        FStar.Stubs.Reflection.Types.term
                        @x3)))
                     ;; def=Pulse.Simplify.fst(90,8-90,19); use=Pulse.Simplify.fst(90,8-90,19)
                     (not
                      ;; def=Pulse.Simplify.fst(90,8-90,19); use=Pulse.Simplify.fst(90,8-90,19)
                      (BoxBool_proj_0
                       (FStar.Pervasives.Native.uu___is_None
                        U_zero
                        FStar.Stubs.Reflection.Types.term
                        @x3))))
                    label_2)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(90,2-95,13)
                       (forall ((@x6 Term))
                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
                          (ApplyTT @x5 @x6))
                         :pattern ((ApplyTT @x5 @x6))
                         :qid @query.9))
                       ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.Simplify.fst(90,2-95,13)
                       (BoxBool_proj_0
                        (FStar.Pervasives.Native.uu___is_Some
                         U_zero
                         FStar.Stubs.Reflection.Types.term
                         @x3)))
                      ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Simplify.fst(90,2-95,13)
                      (forall ((@x6 Term))
                       (! (implies
                         (HasType @x6 FStar.Stubs.Reflection.Types.term)
                         (forall ((@x7 Term))
                          (! (implies
                            (and
                             (HasType @x7 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(90,2-95,13)
                             (forall ((@x8 Term))
                              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
                               (Valid
                                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
                                (ApplyTT @x7 @x8))
                               :pattern ((ApplyTT @x7 @x8))
                               :qid @query.12))
                             ;; def=Pulse.Simplify.fst(90,8-91,10); use=Pulse.Simplify.fst(90,8-91,10)
                             (=
                              @x3
                              (FStar.Pervasives.Native.Some
                               U_zero
                               FStar.Stubs.Reflection.Types.term
                               @x6)))
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType @x8 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                                ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(90,2-95,13)
                                (forall ((@x9 Term))
                                 (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
                                  (Valid
                                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
                                   (ApplyTT @x8 @x9))
                                  :pattern ((ApplyTT @x8 @x9))
                                  :qid @query.14)))
                               ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=Pulse.Simplify.fst(90,2-95,13)
                               (forall ((@x9 Term))
                                (! (implies
                                  (and
                                   (HasType @x9 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                                   ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=Pulse.Simplify.fst(90,2-95,13)
                                   (forall ((@x10 Term))
                                    (! (implies
                                      (forall ((@x11 Term))
                                       (! (implies
                                         (and
                                          (HasType @x11 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                                          ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(90,2-95,13)
                                          (forall ((@x12 Term))
                                           (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
                                            (Valid
                                             ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
                                             (ApplyTT @x11 @x12))
                                            :pattern ((ApplyTT @x11 @x12))
                                            :qid @query.18))
                                          ;; def=Pulse.Simplify.fst(92,11-92,27); use=Pulse.Simplify.fst(92,11-92,27)
                                          (not
                                           ;; def=Pulse.Simplify.fst(92,11-92,27); use=Pulse.Simplify.fst(92,11-92,27)
                                           (BoxBool_proj_0
                                            (FStar.Pervasives.Native.uu___is_Some
                                             U_zero
                                             FStar.Stubs.Reflection.Types.term
                                             @x10)))
                                          ;; def=Pulse.Simplify.fst(92,11-92,27); use=Pulse.Simplify.fst(92,11-92,27)
                                          (not
                                           ;; def=Pulse.Simplify.fst(92,11-92,27); use=Pulse.Simplify.fst(92,11-92,27)
                                           (BoxBool_proj_0
                                            (FStar.Pervasives.Native.uu___is_None
                                             U_zero
                                             FStar.Stubs.Reflection.Types.term
                                             @x10))))
                                         label_3)
                                        :qid @query.17))
                                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
                                      (Valid
                                       ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(90,2-95,13)
                                       (ApplyTT @x9 @x10)))
                                     :weight 0
                                     :pattern ((ApplyTT @x9 @x10))
                                     :qid @query.16)))
                                  ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(92,20-92,24)
                                  (forall ((@x10 Term))
                                   (! (implies
                                     (HasType @x10 Pulse.Simplify.thua_t)
                                     ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(92,11-92,18)
                                     (forall ((@x11 Term))
                                      (! (implies
                                        (HasType
                                         @x11
                                         (FStar.Pervasives.Native.option
                                          U_zero
                                          FStar.Stubs.Reflection.Types.term))
                                        ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(92,11-92,18)
                                        (Valid
                                         ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(92,11-92,18)
                                         (ApplyTT @x9 @x11)))
                                       :qid @query.20)))
                                    :qid @query.19)))
                                 :qid @query.15)))
                              :qid @query.13)))
                           :qid @query.11)))
                        :qid @query.10)))
                     :qid @query.8))))
                 :qid @query.6)))
              :qid @query.5)))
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

; QUERY ID: (Pulse.Simplify.simpl_option, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: 'a -> 'b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.List.Tot.Base.map; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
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
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___105 () Universe)
; universe local constant
(declare-fun uu___106 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall ('a: Type) ('b: Type) (f: (_: 'a -> 'b)) (x: FStar.Pervasives.Native.option 'a).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.Pervasives.Native.option 'b)).
;     (forall (x: FStar.Pervasives.Native.option 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(None? x) /\ ~(Some? x) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let omap’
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
       (HasType @x0 (Tm_type uu___105))
       (HasType @x1 (Tm_type uu___106))
       (HasType @x2 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 uu___105 uu___106))
       (HasType @x3 (FStar.Pervasives.Native.option uu___105 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post uu___106 (FStar.Pervasives.Native.option uu___106 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.Simplify.fst(138,2-140,24)
          (forall ((@x5 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Simplify.fst(138,2-140,24)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Simplify.fst(138,2-140,24)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2))
          ;; def=Pulse.Simplify.fst(137,25-137,26); use=Pulse.Simplify.fst(138,8-138,9)
          (not
           ;; def=Pulse.Simplify.fst(137,25-137,26); use=Pulse.Simplify.fst(138,8-138,9)
           (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None uu___105 @x0 @x3)))
          ;; def=Pulse.Simplify.fst(137,25-137,26); use=Pulse.Simplify.fst(138,8-138,9)
          (not
           ;; def=Pulse.Simplify.fst(137,25-137,26); use=Pulse.Simplify.fst(138,8-138,9)
           (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some uu___105 @x0 @x3))))
         label_1)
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

; QUERY ID: (Pulse.Simplify.omap, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: option term -> prop
(declare-fun Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564 () Term)
; kinding_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564 (Tm_type U_zero))
  :named kinding_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(145,35-145,48); use=Pulse.Simplify.fst(146,2-151,18)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
    :qid Pulse.Simplify_pre_typing_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
  :named Pulse.Simplify_pre_typing_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
; interpretation_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(145,35-145,48); use=Pulse.Simplify.fst(146,2-151,18)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
     (and
      ;; def=Pulse.Simplify.fst(145,35-145,48); use=Pulse.Simplify.fst(146,2-151,18)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Simplify_interpretation_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
    :qid Pulse.Simplify_interpretation_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
  :named Pulse.Simplify_interpretation_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))






; Encoding query formula : forall (t: Pulse.Simplify.thua_t).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term -> Prims.prop)).
;     (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term). p r) ==>
;     (forall (k: (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term -> Prims.prop))
;       .
;         (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;             {:pattern Prims.guard_free (k r)}
;             k r) ==>
;         (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term)
;             (k: (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term -> Prims.prop))
;           .
;             (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                 {:pattern Prims.guard_free (k r)}
;                 k r) ==>
;             (~(Some? r) /\ ~(None? r) ==> Prims.l_False) /\
;             (forall (k:
;                 (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term -> Prims.prop))
;               .
;                 (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                     {:pattern Prims.guard_free (k r)}
;                     k r) ==>
;                 ~(Some? r) ==>
;                 (forall (k:
;                     (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                         -> Prims.prop)).
;                     (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                         {:pattern Prims.guard_free (k r)}
;                         k r) ==>
;                     r == FStar.Pervasives.Native.None ==>
;                     (forall (k:
;                         (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                             -> Prims.prop)).
;                         (forall (r:
;                             FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                             {:pattern Prims.guard_free (k r)}
;                             k r) ==>
;                         (forall (r:
;                             FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term)
;                             (k:
;                             (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                                 -> Prims.prop)).
;                             (forall (r:
;                                 FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                                 {:pattern Prims.guard_free (k r)}
;                                 k r) ==>
;                             ~(Some? r) /\ ~(None? r) ==> Prims.l_False))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let _simpl_proj’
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
      (HasType @x0 Pulse.Simplify.thua_t)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(146,2-151,18)
          (forall ((@x2 Term))
           (! (implies
             (or
              label_1
              (HasType @x2 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(146,2-151,18)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(146,2-151,18)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(146,2-151,18)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(146,2-151,18)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(146,2-151,18)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(146,2-151,18)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(146,2-151,18)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(146,8-146,20)
            (forall ((@x3 Term))
             (! (implies
               (HasType
                @x3
                (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(146,2-151,18)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(146,2-151,18)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(146,2-151,18)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7)))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Simplify.fst(146,2-151,18)
                  (and
                   (implies
                    ;; def=Pulse.Simplify.fst(146,8-146,22); use=Pulse.Simplify.fst(146,8-146,22)
                    (and
                     ;; def=Pulse.Simplify.fst(146,8-146,22); use=Pulse.Simplify.fst(146,8-146,22)
                     (not
                      ;; def=Pulse.Simplify.fst(146,8-146,22); use=Pulse.Simplify.fst(146,8-146,22)
                      (BoxBool_proj_0
                       (FStar.Pervasives.Native.uu___is_Some
                        U_zero
                        FStar.Stubs.Reflection.Types.term
                        @x3)))
                     ;; def=Pulse.Simplify.fst(146,8-146,22); use=Pulse.Simplify.fst(146,8-146,22)
                     (not
                      ;; def=Pulse.Simplify.fst(146,8-146,22); use=Pulse.Simplify.fst(146,8-146,22)
                      (BoxBool_proj_0
                       (FStar.Pervasives.Native.uu___is_None
                        U_zero
                        FStar.Stubs.Reflection.Types.term
                        @x3))))
                    label_2)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(146,2-151,18)
                       (forall ((@x6 Term))
                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(146,2-151,18)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(146,2-151,18)
                          (ApplyTT @x5 @x6))
                         :pattern ((ApplyTT @x5 @x6))
                         :qid @query.9))
                       ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=Pulse.Simplify.fst(146,2-151,18)
                       (not
                        ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.Simplify.fst(146,2-151,18)
                        (BoxBool_proj_0
                         (FStar.Pervasives.Native.uu___is_Some
                          U_zero
                          FStar.Stubs.Reflection.Types.term
                          @x3))))
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                          ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(146,2-151,18)
                          (forall ((@x7 Term))
                           (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(146,2-151,18)
                            (Valid
                             ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(146,2-151,18)
                             (ApplyTT @x6 @x7))
                            :pattern ((ApplyTT @x6 @x7))
                            :qid @query.11))
                          ;; def=Pulse.Simplify.fst(146,8-148,8); use=Pulse.Simplify.fst(146,8-148,8)
                          (=
                           @x3
                           (FStar.Pervasives.Native.None U_zero FStar.Stubs.Reflection.Types.term)))
                         (forall ((@x7 Term))
                          (! (implies
                            (and
                             (HasType @x7 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(146,2-151,18)
                             (forall ((@x8 Term))
                              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(146,2-151,18)
                               (Valid
                                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(146,2-151,18)
                                (ApplyTT @x7 @x8))
                               :pattern ((ApplyTT @x7 @x8))
                               :qid @query.13)))
                            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(149,10-149,22)
                            (forall ((@x8 Term))
                             (! (implies
                               (HasType
                                @x8
                                (FStar.Pervasives.Native.option
                                 U_zero
                                 FStar.Stubs.Reflection.Types.term))
                               (forall ((@x9 Term))
                                (! (implies
                                  (and
                                   (HasType @x9 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(146,2-151,18)
                                   (forall ((@x10 Term))
                                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(146,2-151,18)
                                     (Valid
                                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(146,2-151,18)
                                      (ApplyTT @x9 @x10))
                                     :pattern ((ApplyTT @x9 @x10))
                                     :qid @query.16))
                                   ;; def=Pulse.Simplify.fst(149,10-149,24); use=Pulse.Simplify.fst(149,10-149,24)
                                   (not
                                    ;; def=Pulse.Simplify.fst(149,10-149,24); use=Pulse.Simplify.fst(149,10-149,24)
                                    (BoxBool_proj_0
                                     (FStar.Pervasives.Native.uu___is_Some
                                      U_zero
                                      FStar.Stubs.Reflection.Types.term
                                      @x8)))
                                   ;; def=Pulse.Simplify.fst(149,10-149,24); use=Pulse.Simplify.fst(149,10-149,24)
                                   (not
                                    ;; def=Pulse.Simplify.fst(149,10-149,24); use=Pulse.Simplify.fst(149,10-149,24)
                                    (BoxBool_proj_0
                                     (FStar.Pervasives.Native.uu___is_None
                                      U_zero
                                      FStar.Stubs.Reflection.Types.term
                                      @x8))))
                                  label_3)
                                 :qid @query.15)))
                              :qid @query.14)))
                           :qid @query.12)))
                        :qid @query.10)))
                     :qid @query.8))))
                 :qid @query.6)))
              :qid @query.5)))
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

; QUERY ID: (Pulse.Simplify._simpl_proj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: thua_t -> prop
(declare-fun Tm_arrow_d79425371064aefe8d4b8911204776f8 () Term)
; kinding_Tm_arrow_d79425371064aefe8d4b8911204776f8
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_d79425371064aefe8d4b8911204776f8 (Tm_type U_zero))
  :named kinding_Tm_arrow_d79425371064aefe8d4b8911204776f8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(153,34-153,40); use=Pulse.Simplify.fst(154,2-156,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_d79425371064aefe8d4b8911204776f8)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_d79425371064aefe8d4b8911204776f8))
    :qid Pulse.Simplify_pre_typing_Tm_arrow_d79425371064aefe8d4b8911204776f8))
  :named Pulse.Simplify_pre_typing_Tm_arrow_d79425371064aefe8d4b8911204776f8))
; interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(153,34-153,40); use=Pulse.Simplify.fst(154,2-156,13)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_d79425371064aefe8d4b8911204776f8)
     (and
      ;; def=Pulse.Simplify.fst(153,34-153,40); use=Pulse.Simplify.fst(154,2-156,13)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Pulse.Simplify.thua_t) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Simplify_interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_d79425371064aefe8d4b8911204776f8))
    :qid Pulse.Simplify_interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8))
  :named Pulse.Simplify_interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8))


; Encoding query formula : forall (t: Pulse.Simplify.thua_t).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;     (forall (r: Pulse.Simplify.thua_t). p r) ==>
;     (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;         (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term)
;             (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;             (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;             ~(Some? r) /\ ~(None? r) ==> Prims.l_False))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let simpl_proj’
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
      (HasType @x0 Pulse.Simplify.thua_t)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_d79425371064aefe8d4b8911204776f8)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(154,2-156,13)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Pulse.Simplify.thua_t))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(154,2-156,13)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(154,2-156,13)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(154,2-156,13)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(154,2-156,13)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_d79425371064aefe8d4b8911204776f8)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(154,2-156,13)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(154,2-156,13)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(154,2-156,13)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(154,8-154,19)
            (forall ((@x3 Term))
             (! (implies
               (HasType
                @x3
                (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(154,2-156,13)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(154,2-156,13)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(154,2-156,13)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7))
                   ;; def=Pulse.Simplify.fst(154,8-154,21); use=Pulse.Simplify.fst(154,8-154,21)
                   (not
                    ;; def=Pulse.Simplify.fst(154,8-154,21); use=Pulse.Simplify.fst(154,8-154,21)
                    (BoxBool_proj_0
                     (FStar.Pervasives.Native.uu___is_Some
                      U_zero
                      FStar.Stubs.Reflection.Types.term
                      @x3)))
                   ;; def=Pulse.Simplify.fst(154,8-154,21); use=Pulse.Simplify.fst(154,8-154,21)
                   (not
                    ;; def=Pulse.Simplify.fst(154,8-154,21); use=Pulse.Simplify.fst(154,8-154,21)
                    (BoxBool_proj_0
                     (FStar.Pervasives.Native.uu___is_None
                      U_zero
                      FStar.Stubs.Reflection.Types.term
                      @x3))))
                  label_2)
                 :qid @query.6)))
              :qid @query.5)))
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

; QUERY ID: (Pulse.Simplify.simpl_proj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Stubs.Reflection.Types.typ () Term)
; Equation for FStar.Stubs.Reflection.Types.typ
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= FStar.Stubs.Reflection.Types.typ FStar.Stubs.Reflection.Types.term)
  :named equation_FStar.Stubs.Reflection.Types.typ))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.typ (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.typ))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.typ (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.typ))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: thua_t -> prop
(declare-fun Tm_arrow_d79425371064aefe8d4b8911204776f8 () Term)
; kinding_Tm_arrow_d79425371064aefe8d4b8911204776f8
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_d79425371064aefe8d4b8911204776f8 (Tm_type U_zero))
  :named kinding_Tm_arrow_d79425371064aefe8d4b8911204776f8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(182,41-182,47); use=Pulse.Simplify.fst(183,2-189,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_d79425371064aefe8d4b8911204776f8)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_d79425371064aefe8d4b8911204776f8))
    :qid Pulse.Simplify_pre_typing_Tm_arrow_d79425371064aefe8d4b8911204776f8))
  :named Pulse.Simplify_pre_typing_Tm_arrow_d79425371064aefe8d4b8911204776f8))
; interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(182,41-182,47); use=Pulse.Simplify.fst(183,2-189,13)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_d79425371064aefe8d4b8911204776f8)
     (and
      ;; def=Pulse.Simplify.fst(182,41-182,47); use=Pulse.Simplify.fst(183,2-189,13)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Pulse.Simplify.thua_t) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Simplify_interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_d79425371064aefe8d4b8911204776f8))
    :qid Pulse.Simplify_interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8))
  :named Pulse.Simplify_interpretation_Tm_arrow_d79425371064aefe8d4b8911204776f8))





; _: option (typ & term) -> prop
(declare-fun Tm_arrow_32a15759406f67ad863e481d0ee74037 () Term)
; kinding_Tm_arrow_32a15759406f67ad863e481d0ee74037
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_32a15759406f67ad863e481d0ee74037 (Tm_type U_zero))
  :named kinding_Tm_arrow_32a15759406f67ad863e481d0ee74037))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(170,31-170,52); use=Pulse.Simplify.fst(183,2-189,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_32a15759406f67ad863e481d0ee74037)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_32a15759406f67ad863e481d0ee74037))
    :qid Pulse.Simplify_pre_typing_Tm_arrow_32a15759406f67ad863e481d0ee74037))
  :named Pulse.Simplify_pre_typing_Tm_arrow_32a15759406f67ad863e481d0ee74037))
; interpretation_Tm_arrow_32a15759406f67ad863e481d0ee74037
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Simplify.fst(170,31-170,52); use=Pulse.Simplify.fst(183,2-189,13)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_32a15759406f67ad863e481d0ee74037)
     (and
      ;; def=Pulse.Simplify.fst(170,31-170,52); use=Pulse.Simplify.fst(183,2-189,13)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.Pervasives.Native.option
           U_zero
           (FStar.Pervasives.Native.tuple2
            U_zero
            U_zero
            FStar.Stubs.Reflection.Types.typ
            FStar.Stubs.Reflection.Types.term)))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Simplify_interpretation_Tm_arrow_32a15759406f67ad863e481d0ee74037.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_32a15759406f67ad863e481d0ee74037))
    :qid Pulse.Simplify_interpretation_Tm_arrow_32a15759406f67ad863e481d0ee74037))
  :named Pulse.Simplify_interpretation_Tm_arrow_32a15759406f67ad863e481d0ee74037))

; Encoding query formula : forall (t: Pulse.Simplify.thua_t).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;     (forall (r: Pulse.Simplify.thua_t). p r) ==>
;     (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;         (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r:
;             FStar.Pervasives.Native.option (FStar.Stubs.Reflection.Types.typ &
;                 FStar.Stubs.Reflection.Types.term))
;             (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;             (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;             (~(Some? r) /\ ~(None? r) ==> Prims.l_False) /\
;             (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                 (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;                 Some? r ==>
;                 (forall (x: FStar.Stubs.Reflection.Types.typ)
;                     (x: FStar.Stubs.Reflection.Types.term)
;                     (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                     (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;                     r == FStar.Pervasives.Native.Some (x, x) ==>
;                     (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                         (forall (r: Pulse.Simplify.thua_t). {:pattern Prims.guard_free (k r)} k r) ==>
;                         (forall (k:
;                             (
;                                   _:
;                                     FStar.Pervasives.Native.option (FStar.Stubs.Reflection.Types.typ &
;                                         FStar.Stubs.Reflection.Types.term)
;                                 -> Prims.prop)).
;                             (forall (r:
;                                 FStar.Pervasives.Native.option (FStar.Stubs.Reflection.Types.typ &
;                                     FStar.Stubs.Reflection.Types.term)).
;                                 {:pattern Prims.guard_free (k r)}
;                                 (forall (k: (_: Pulse.Simplify.thua_t -> Prims.prop)).
;                                     (forall (r: Pulse.Simplify.thua_t).
;                                         {:pattern Prims.guard_free (k r)}
;                                         k r) ==>
;                                     ~(Some? r) /\ ~(None? r) ==> Prims.l_False) ==>
;                                 k r) ==>
;                             (forall (r: Pulse.Simplify.thua_t)
;                                 (r:
;                                 FStar.Pervasives.Native.option (FStar.Stubs.Reflection.Types.typ &
;                                     FStar.Stubs.Reflection.Types.term)).
;                                 k r)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let simpl_reveal_hide’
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
      (HasType @x0 Pulse.Simplify.thua_t)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_d79425371064aefe8d4b8911204776f8)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(183,2-189,13)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Pulse.Simplify.thua_t))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(183,2-189,13)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(183,2-189,13)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(183,2-189,13)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(183,2-189,13)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_d79425371064aefe8d4b8911204776f8)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(183,2-189,13)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(183,8-183,17)
            (forall ((@x3 Term))
             (! (implies
               (HasType
                @x3
                (FStar.Pervasives.Native.option
                 U_zero
                 (FStar.Pervasives.Native.tuple2
                  U_zero
                  U_zero
                  FStar.Stubs.Reflection.Types.typ
                  FStar.Stubs.Reflection.Types.term)))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(183,2-189,13)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7)))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Simplify.fst(183,2-189,13)
                  (and
                   (implies
                    ;; def=Pulse.Simplify.fst(183,8-183,19); use=Pulse.Simplify.fst(183,8-183,19)
                    (and
                     ;; def=Pulse.Simplify.fst(183,8-183,19); use=Pulse.Simplify.fst(183,8-183,19)
                     (not
                      ;; def=Pulse.Simplify.fst(183,8-183,19); use=Pulse.Simplify.fst(183,8-183,19)
                      (BoxBool_proj_0
                       (FStar.Pervasives.Native.uu___is_Some
                        U_zero
                        (FStar.Pervasives.Native.tuple2
                         U_zero
                         U_zero
                         FStar.Stubs.Reflection.Types.typ
                         FStar.Stubs.Reflection.Types.term)
                        @x3)))
                     ;; def=Pulse.Simplify.fst(183,8-183,19); use=Pulse.Simplify.fst(183,8-183,19)
                     (not
                      ;; def=Pulse.Simplify.fst(183,8-183,19); use=Pulse.Simplify.fst(183,8-183,19)
                      (BoxBool_proj_0
                       (FStar.Pervasives.Native.uu___is_None
                        U_zero
                        (FStar.Pervasives.Native.tuple2
                         U_zero
                         U_zero
                         FStar.Stubs.Reflection.Types.typ
                         FStar.Stubs.Reflection.Types.term)
                        @x3))))
                    label_2)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(183,2-189,13)
                       (forall ((@x6 Term))
                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
                          (ApplyTT @x5 @x6))
                         :pattern ((ApplyTT @x5 @x6))
                         :qid @query.9))
                       ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.Simplify.fst(183,2-189,13)
                       (BoxBool_proj_0
                        (FStar.Pervasives.Native.uu___is_Some
                         U_zero
                         (FStar.Pervasives.Native.tuple2
                          U_zero
                          U_zero
                          FStar.Stubs.Reflection.Types.typ
                          FStar.Stubs.Reflection.Types.term)
                         @x3)))
                      ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Simplify.fst(183,2-189,13)
                      (forall ((@x6 Term))
                       (! (implies
                         (HasType @x6 FStar.Stubs.Reflection.Types.typ)
                         ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Simplify.fst(183,2-189,13)
                         (forall ((@x7 Term))
                          (! (implies
                            (HasType @x7 FStar.Stubs.Reflection.Types.term)
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType @x8 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                                ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(183,2-189,13)
                                (forall ((@x9 Term))
                                 (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
                                  (Valid
                                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
                                   (ApplyTT @x8 @x9))
                                  :pattern ((ApplyTT @x8 @x9))
                                  :qid @query.13))
                                ;; def=Pulse.Simplify.fst(183,8-184,15); use=Pulse.Simplify.fst(183,8-184,15)
                                (=
                                 @x3
                                 (FStar.Pervasives.Native.Some
                                  U_zero
                                  (FStar.Pervasives.Native.tuple2
                                   U_zero
                                   U_zero
                                   FStar.Stubs.Reflection.Types.typ
                                   FStar.Stubs.Reflection.Types.term)
                                  (FStar.Pervasives.Native.Mktuple2
                                   U_zero
                                   U_zero
                                   FStar.Stubs.Reflection.Types.typ
                                   FStar.Stubs.Reflection.Types.term
                                   @x6
                                   @x7))))
                               (forall ((@x9 Term))
                                (! (implies
                                  (and
                                   (HasType @x9 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(183,2-189,13)
                                   (forall ((@x10 Term))
                                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
                                     (Valid
                                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
                                      (ApplyTT @x9 @x10))
                                     :pattern ((ApplyTT @x9 @x10))
                                     :qid @query.15)))
                                  ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=Pulse.Simplify.fst(183,2-189,13)
                                  (forall ((@x10 Term))
                                   (! (implies
                                     (and
                                      (HasType @x10 Tm_arrow_32a15759406f67ad863e481d0ee74037)
                                      ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=Pulse.Simplify.fst(183,2-189,13)
                                      (forall ((@x11 Term))
                                       (! (implies
                                         (forall ((@x12 Term))
                                          (! (implies
                                            (and
                                             (HasType @x12 Tm_arrow_d79425371064aefe8d4b8911204776f8)
                                             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Simplify.fst(183,2-189,13)
                                             (forall ((@x13 Term))
                                              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
                                               (Valid
                                                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
                                                (ApplyTT @x12 @x13))
                                               :pattern ((ApplyTT @x12 @x13))
                                               :qid @query.19))
                                             ;; def=Pulse.Simplify.fst(185,16-185,32); use=Pulse.Simplify.fst(185,16-185,32)
                                             (not
                                              ;; def=Pulse.Simplify.fst(185,16-185,32); use=Pulse.Simplify.fst(185,16-185,32)
                                              (BoxBool_proj_0
                                               (FStar.Pervasives.Native.uu___is_Some
                                                U_zero
                                                (FStar.Pervasives.Native.tuple2
                                                 U_zero
                                                 U_zero
                                                 FStar.Stubs.Reflection.Types.typ
                                                 FStar.Stubs.Reflection.Types.term)
                                                @x11)))
                                             ;; def=Pulse.Simplify.fst(185,16-185,32); use=Pulse.Simplify.fst(185,16-185,32)
                                             (not
                                              ;; def=Pulse.Simplify.fst(185,16-185,32); use=Pulse.Simplify.fst(185,16-185,32)
                                              (BoxBool_proj_0
                                               (FStar.Pervasives.Native.uu___is_None
                                                U_zero
                                                (FStar.Pervasives.Native.tuple2
                                                 U_zero
                                                 U_zero
                                                 FStar.Stubs.Reflection.Types.typ
                                                 FStar.Stubs.Reflection.Types.term)
                                                @x11))))
                                            label_3)
                                           :qid @query.18))
                                         ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
                                         (Valid
                                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Simplify.fst(183,2-189,13)
                                          (ApplyTT @x10 @x11)))
                                        :weight 0
                                        :pattern ((ApplyTT @x10 @x11))
                                        :qid @query.17)))
                                     ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(185,25-185,29)
                                     (forall ((@x11 Term))
                                      (! (implies
                                        (HasType @x11 Pulse.Simplify.thua_t)
                                        ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Simplify.fst(185,16-185,23)
                                        (forall ((@x12 Term))
                                         (! (implies
                                           (HasType
                                            @x12
                                            (FStar.Pervasives.Native.option
                                             U_zero
                                             (FStar.Pervasives.Native.tuple2
                                              U_zero
                                              U_zero
                                              FStar.Stubs.Reflection.Types.typ
                                              FStar.Stubs.Reflection.Types.term)))
                                           ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(185,16-185,23)
                                           (Valid
                                            ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Simplify.fst(185,16-185,23)
                                            (ApplyTT @x10 @x12)))
                                          :qid @query.21)))
                                       :qid @query.20)))
                                    :qid @query.16)))
                                 :qid @query.14)))
                              :qid @query.12)))
                           :qid @query.11)))
                        :qid @query.10)))
                     :qid @query.8))))
                 :qid @query.6)))
              :qid @query.5)))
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

; QUERY ID: (Pulse.Simplify.simpl_reveal_hide, 1)
; STATUS: unsat
