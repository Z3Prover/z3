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
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Stubs.Reflection.Types.sigelt () Term)
(declare-fun FStar.Stubs.Reflection.Types.term () Term)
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
(declare-fun FStar.Tactics.NamedView.term () Term)
; Constructor
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial () Term)
; Constructor base
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial@base () Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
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
(declare-fun Prims.int () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.sigelt; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 122 (Term_constr_id FStar.Stubs.Reflection.Types.sigelt))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.sigelt))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 110 (Term_constr_id FStar.Stubs.Reflection.Types.term))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.term))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
; Equation for FStar.Tactics.NamedView.term
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.term FStar.Stubs.Reflection.Types.term)
  :named equation_FStar.Tactics.NamedView.term))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.sigelt; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.sigelt (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.sigelt))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.term))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.term (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.term))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.sigelt; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.sigelt (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.sigelt))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.term))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.term (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.term))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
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
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: option (list int) -> prop
(declare-fun Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c () Term)
; kinding_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c (Tm_type U_zero))
  :named kinding_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(82,40-82,59); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))
; interpretation_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(82,40-82,59); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c)
     (and
      ;; def=FStar.Tactics.Typeclasses.fst(82,40-82,59); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Pervasives.Native.option U_zero (Prims.list U_zero Prims.int)))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))




; Encoding query formula : forall (se: FStar.Stubs.Reflection.Types.sigelt).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Pervasives.Native.option (Prims.list Prims.int) -> Prims.prop)).
;     (forall (r: FStar.Pervasives.Native.option (Prims.list Prims.int)). p r) ==>
;     (forall (k: (_: FStar.Pervasives.Native.option (Prims.list Prims.int) -> Prims.prop)).
;         (forall (r: FStar.Pervasives.Native.option (Prims.list Prims.int)).
;             {:pattern Prims.guard_free (k r)}
;             k r) ==>
;         (forall (r: Prims.list FStar.Stubs.Reflection.Types.term)
;             (k: (_: FStar.Pervasives.Native.option (Prims.list Prims.int) -> Prims.prop)).
;             (forall (r: FStar.Pervasives.Native.option (Prims.list Prims.int)).
;                 {:pattern Prims.guard_free (k r)}
;                 k r) ==>
;             (forall (attrs: Prims.list FStar.Tactics.NamedView.term).
;                 (* - Could not prove post-condition *)
;                 forall (p: (_: FStar.Pervasives.Native.option (Prims.list Prims.int) -> Prims.prop))
;                 .
;                   (forall (r: FStar.Pervasives.Native.option (Prims.list Prims.int)). p r) ==>
;                   (forall (k:
;                       (_: FStar.Pervasives.Native.option (Prims.list Prims.int) -> Prims.prop)).
;                       (forall (r: FStar.Pervasives.Native.option (Prims.list Prims.int)).
;                           {:pattern Prims.guard_free (k r)}
;                           k r) ==>
;                       ~(Nil? attrs) /\ ~(Cons? attrs) ==> Prims.l_False))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let extract_fundeps’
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
      (HasType @x0 FStar.Stubs.Reflection.Types.sigelt)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
          (forall ((@x2 Term))
           (! (implies
             (or
              label_1
              (HasType @x2 (FStar.Pervasives.Native.option U_zero (Prims.list U_zero Prims.int))))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(83,14-83,20)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (Prims.list U_zero FStar.Stubs.Reflection.Types.term))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(82,61-97,13)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7)))
                  ;; def=FStar.Tactics.Typeclasses.fst(83,41-97,13); use=FStar.Tactics.Typeclasses.fst(83,41-97,13)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 (Prims.list U_zero FStar.Tactics.NamedView.term))
                     ;; def=FStar.Tactics.Typeclasses.fst(83,41-97,13); use=FStar.Tactics.Typeclasses.fst(83,41-97,13)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c)
                         ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(85,4-95,18)
                         (forall ((@x7 Term))
                          (! (implies
                            (or
                             label_2
                             (HasType
                              @x7
                              (FStar.Pervasives.Native.option U_zero (Prims.list U_zero Prims.int))))
                            ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(85,4-95,18)
                            (Valid
                             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(85,4-95,18)
                             (ApplyTT @x6 @x7)))
                           :pattern
                            (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(85,4-95,18)
                             (Valid
                              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(85,4-95,18)
                              (ApplyTT @x6 @x7)))
                           :qid @query.10)))
                        ;; def=FStar.Tactics.Typeclasses.fst(83,41-97,13); use=FStar.Tactics.Typeclasses.fst(83,41-97,13)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c)
                            ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(85,4-95,18)
                            (forall ((@x8 Term))
                             (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(85,4-95,18)
                              (Valid
                               ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(85,4-95,18)
                               (ApplyTT @x7 @x8))
                              :pattern ((ApplyTT @x7 @x8))
                              :qid @query.12))
                            ;; def=FStar.Tactics.Typeclasses.fst(84,15-84,20); use=FStar.Tactics.Typeclasses.fst(85,10-85,15)
                            (not
                             ;; def=FStar.Tactics.Typeclasses.fst(84,15-84,20); use=FStar.Tactics.Typeclasses.fst(85,10-85,15)
                             (BoxBool_proj_0
                              (Prims.uu___is_Nil U_zero FStar.Tactics.NamedView.term @x5)))
                            ;; def=FStar.Tactics.Typeclasses.fst(84,15-84,20); use=FStar.Tactics.Typeclasses.fst(85,10-85,15)
                            (not
                             ;; def=FStar.Tactics.Typeclasses.fst(84,15-84,20); use=FStar.Tactics.Typeclasses.fst(85,10-85,15)
                             (BoxBool_proj_0
                              (Prims.uu___is_Cons U_zero FStar.Tactics.NamedView.term @x5))))
                           label_3)
                          :qid @query.11)))
                       :qid @query.9)))
                    :qid @query.8)))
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

; QUERY ID: (FStar.Tactics.Typeclasses.extract_fundeps, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Stubs.Reflection.Types.fv () Term)
; Constructor
(declare-fun FStar.Tactics.Typeclasses.Mkglb_entry (Term Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mkglb_entry_@class_name (Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mkglb_entry_@instances (Term) Term)
; Constructor
(declare-fun FStar.Tactics.Typeclasses.Mkglb_inst (Term Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mkglb_inst_@inst_name (Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mkglb_inst_@noinst (Term) Term)
; Constructor
(declare-fun FStar.Tactics.Typeclasses.glb_entry () Term)
; Constructor
(declare-fun FStar.Tactics.Typeclasses.glb_inst () Term)
; Discriminator definition
(define-fun is-FStar.Tactics.Typeclasses.Mkglb_entry ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 134)
  (=
   __@x0
   (FStar.Tactics.Typeclasses.Mkglb_entry
    (FStar.Tactics.Typeclasses.Mkglb_entry_@class_name __@x0)
    (FStar.Tactics.Typeclasses.Mkglb_entry_@instances __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.Typeclasses.Mkglb_inst ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 120)
  (=
   __@x0
   (FStar.Tactics.Typeclasses.Mkglb_inst
    (FStar.Tactics.Typeclasses.Mkglb_inst_@inst_name __@x0)
    (FStar.Tactics.Typeclasses.Mkglb_inst_@noinst __@x0)))))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 116 (Term_constr_id FStar.Stubs.Reflection.Types.fv))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.fv))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_entry; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_entry; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(54,5-54,14); use=FStar.Tactics.Typeclasses.fst(54,5-54,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 134 (Term_constr_id (FStar.Tactics.Typeclasses.Mkglb_entry @x0 @x1)))
    :pattern ((FStar.Tactics.Typeclasses.Mkglb_entry @x0 @x1))
    :qid constructor_distinct_FStar.Tactics.Typeclasses.Mkglb_entry))
  :named constructor_distinct_FStar.Tactics.Typeclasses.Mkglb_entry))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_inst; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_inst; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(48,5-48,13); use=FStar.Tactics.Typeclasses.fst(48,5-48,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 120 (Term_constr_id (FStar.Tactics.Typeclasses.Mkglb_inst @x0 @x1)))
    :pattern ((FStar.Tactics.Typeclasses.Mkglb_inst @x0 @x1))
    :qid constructor_distinct_FStar.Tactics.Typeclasses.Mkglb_inst))
  :named constructor_distinct_FStar.Tactics.Typeclasses.Mkglb_inst))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_entry; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_entry; Namespace FStar.Tactics.Typeclasses
(assert
 (! (= 128 (Term_constr_id FStar.Tactics.Typeclasses.glb_entry))
  :named constructor_distinct_FStar.Tactics.Typeclasses.glb_entry))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_inst; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_inst; Namespace FStar.Tactics.Typeclasses
(assert
 (! (= 114 (Term_constr_id FStar.Tactics.Typeclasses.glb_inst))
  :named constructor_distinct_FStar.Tactics.Typeclasses.glb_inst))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_entry; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_entry; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(54,5-54,14); use=FStar.Tactics.Typeclasses.fst(54,5-54,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.Typeclasses.Mkglb_entry @x1 @x2)
      FStar.Tactics.Typeclasses.glb_entry)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.Typeclasses.glb_inst))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.Typeclasses.Mkglb_entry @x1 @x2)
       FStar.Tactics.Typeclasses.glb_entry))
    :qid data_elim_FStar.Tactics.Typeclasses.Mkglb_entry))
  :named data_elim_FStar.Tactics.Typeclasses.Mkglb_entry))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_inst; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_inst; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(48,5-48,13); use=FStar.Tactics.Typeclasses.fst(48,5-48,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.Typeclasses.Mkglb_inst @x1 @x2)
      FStar.Tactics.Typeclasses.glb_inst)
     (and (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv) (HasTypeFuel @u0 @x2 Prims.bool)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.Typeclasses.Mkglb_inst @x1 @x2)
       FStar.Tactics.Typeclasses.glb_inst))
    :qid data_elim_FStar.Tactics.Typeclasses.Mkglb_inst))
  :named data_elim_FStar.Tactics.Typeclasses.Mkglb_inst))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_entry; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_entry; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(54,5-54,14); use=FStar.Tactics.Typeclasses.fst(54,5-54,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.Typeclasses.glb_inst)))
     (HasTypeFuel
      @u0
      (FStar.Tactics.Typeclasses.Mkglb_entry @x1 @x2)
      FStar.Tactics.Typeclasses.glb_entry))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.Typeclasses.Mkglb_entry @x1 @x2)
       FStar.Tactics.Typeclasses.glb_entry))
    :qid data_typing_intro_FStar.Tactics.Typeclasses.Mkglb_entry@tok))
  :named data_typing_intro_FStar.Tactics.Typeclasses.Mkglb_entry@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_inst; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_inst; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(48,5-48,13); use=FStar.Tactics.Typeclasses.fst(48,5-48,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv) (HasTypeFuel @u0 @x2 Prims.bool))
     (HasTypeFuel
      @u0
      (FStar.Tactics.Typeclasses.Mkglb_inst @x1 @x2)
      FStar.Tactics.Typeclasses.glb_inst))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.Typeclasses.Mkglb_inst @x1 @x2)
       FStar.Tactics.Typeclasses.glb_inst))
    :qid data_typing_intro_FStar.Tactics.Typeclasses.Mkglb_inst@tok))
  :named data_typing_intro_FStar.Tactics.Typeclasses.Mkglb_inst@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_entry; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_entry; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(54,5-54,14); use=FStar.Tactics.Typeclasses.fst(54,5-54,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.Typeclasses.glb_entry)
     (is-FStar.Tactics.Typeclasses.Mkglb_entry @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Tactics.Typeclasses.glb_entry))
    :qid fuel_guarded_inversion_FStar.Tactics.Typeclasses.glb_entry))
  :named fuel_guarded_inversion_FStar.Tactics.Typeclasses.glb_entry))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_inst; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_inst; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(48,5-48,13); use=FStar.Tactics.Typeclasses.fst(48,5-48,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.Typeclasses.glb_inst)
     (is-FStar.Tactics.Typeclasses.Mkglb_inst @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Tactics.Typeclasses.glb_inst))
    :qid fuel_guarded_inversion_FStar.Tactics.Typeclasses.glb_inst))
  :named fuel_guarded_inversion_FStar.Tactics.Typeclasses.glb_inst))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.fv (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.fv))
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_entry; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_entry; Namespace FStar.Tactics.Typeclasses
(assert
 (! (HasType FStar.Tactics.Typeclasses.glb_entry (Tm_type U_zero))
  :named kinding_FStar.Tactics.Typeclasses.glb_entry@tok))
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_inst; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_inst; Namespace FStar.Tactics.Typeclasses
(assert
 (! (HasType FStar.Tactics.Typeclasses.glb_inst (Tm_type U_zero))
  :named kinding_FStar.Tactics.Typeclasses.glb_inst@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_entry; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_entry; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(54,5-54,14); use=FStar.Tactics.Typeclasses.fst(54,5-54,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mkglb_entry_@class_name
      (FStar.Tactics.Typeclasses.Mkglb_entry @x0 @x1))
     @x0)
    :pattern ((FStar.Tactics.Typeclasses.Mkglb_entry @x0 @x1))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mkglb_entry_@class_name))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mkglb_entry_@class_name))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_entry; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_entry; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(54,5-54,14); use=FStar.Tactics.Typeclasses.fst(54,5-54,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mkglb_entry_@instances
      (FStar.Tactics.Typeclasses.Mkglb_entry @x0 @x1))
     @x1)
    :pattern ((FStar.Tactics.Typeclasses.Mkglb_entry @x0 @x1))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mkglb_entry_@instances))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mkglb_entry_@instances))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_inst; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_inst; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(48,5-48,13); use=FStar.Tactics.Typeclasses.fst(48,5-48,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mkglb_inst_@inst_name (FStar.Tactics.Typeclasses.Mkglb_inst @x0 @x1))
     @x0)
    :pattern ((FStar.Tactics.Typeclasses.Mkglb_inst @x0 @x1))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mkglb_inst_@inst_name))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mkglb_inst_@inst_name))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_inst; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_inst; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(48,5-48,13); use=FStar.Tactics.Typeclasses.fst(48,5-48,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mkglb_inst_@noinst (FStar.Tactics.Typeclasses.Mkglb_inst @x0 @x1))
     @x1)
    :pattern ((FStar.Tactics.Typeclasses.Mkglb_inst @x0 @x1))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mkglb_inst_@noinst))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mkglb_inst_@noinst))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_entry; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_entry; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(54,5-54,14); use=FStar.Tactics.Typeclasses.fst(54,5-54,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.Typeclasses.Mkglb_entry @x1 @x2)
      FStar.Tactics.Typeclasses.glb_entry)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.Typeclasses.Mkglb_entry @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.Typeclasses.Mkglb_entry @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.Typeclasses.Mkglb_entry @x1 @x2)
       FStar.Tactics.Typeclasses.glb_entry))
    :qid subterm_ordering_FStar.Tactics.Typeclasses.Mkglb_entry))
  :named subterm_ordering_FStar.Tactics.Typeclasses.Mkglb_entry))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.Typeclasses.glb_inst; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkglb_inst; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(48,5-48,13); use=FStar.Tactics.Typeclasses.fst(48,5-48,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.Typeclasses.Mkglb_inst @x1 @x2)
      FStar.Tactics.Typeclasses.glb_inst)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.Typeclasses.Mkglb_inst @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.Typeclasses.Mkglb_inst @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.Typeclasses.Mkglb_inst @x1 @x2)
       FStar.Tactics.Typeclasses.glb_inst))
    :qid subterm_ordering_FStar.Tactics.Typeclasses.Mkglb_inst))
  :named subterm_ordering_FStar.Tactics.Typeclasses.Mkglb_inst))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.fv (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.fv))
(push) ;; push{1
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Typeclasses.compact (Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Typeclasses.compact@tok () Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: list glb_entry -> prop
(declare-fun Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c () Term)
; kinding_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c (Tm_type U_zero))
  :named kinding_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(134,44-134,60); use=FStar.Tactics.Typeclasses.fst(135,2-141,21)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))
; interpretation_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(134,44-134,60); use=FStar.Tactics.Typeclasses.fst(135,2-141,21)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
     (and
      ;; def=FStar.Tactics.Typeclasses.fst(134,44-134,60); use=FStar.Tactics.Typeclasses.fst(135,2-141,21)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Prims.list U_zero FStar.Tactics.Typeclasses.glb_entry))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))

; Encoding query formula : forall (xs: Prims.list FStar.Tactics.Typeclasses.glb_entry).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.list FStar.Tactics.Typeclasses.glb_entry -> Prims.prop)).
;     (forall (r: Prims.list FStar.Tactics.Typeclasses.glb_entry). p r) ==>
;     (forall (k: (_: Prims.list FStar.Tactics.Typeclasses.glb_entry -> Prims.prop)).
;         (forall (r: Prims.list FStar.Tactics.Typeclasses.glb_entry).
;             {:pattern Prims.guard_free (k r)}
;             k r) ==>
;         ~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec compact’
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
      (HasType @x0 (Prims.list U_zero FStar.Tactics.Typeclasses.glb_entry))
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(135,2-141,21)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 (Prims.list U_zero FStar.Tactics.Typeclasses.glb_entry)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(135,2-141,21)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(135,2-141,21)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(135,2-141,21)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(135,2-141,21)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(135,2-141,21)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(135,2-141,21)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(135,2-141,21)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4))
             ;; def=FStar.Tactics.Typeclasses.fst(134,17-134,19); use=FStar.Tactics.Typeclasses.fst(135,8-135,10)
             (not
              ;; def=FStar.Tactics.Typeclasses.fst(134,17-134,19); use=FStar.Tactics.Typeclasses.fst(135,8-135,10)
              (BoxBool_proj_0 (Prims.uu___is_Nil U_zero FStar.Tactics.Typeclasses.glb_entry @x0)))
             ;; def=FStar.Tactics.Typeclasses.fst(134,17-134,19); use=FStar.Tactics.Typeclasses.fst(135,8-135,10)
             (not
              ;; def=FStar.Tactics.Typeclasses.fst(134,17-134,19); use=FStar.Tactics.Typeclasses.fst(135,8-135,10)
              (BoxBool_proj_0 (Prims.uu___is_Cons U_zero FStar.Tactics.Typeclasses.glb_entry @x0))))
            label_2)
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

; QUERY ID: (FStar.Tactics.Typeclasses.compact, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Stubs.Reflection.Types.env () Term)
(declare-fun FStar.Stubs.Reflection.Types.name (Dummy_sort) Term)
(declare-fun FStar.Stubs.Reflection.V2.Builtins.inspect_fv (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Builtins.lookup_typ (Term Term) Term)
(declare-fun Prims.string () Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.env; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 113 (Term_constr_id FStar.Stubs.Reflection.Types.env))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.env))
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
; Equation for FStar.Stubs.Reflection.Types.name
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.name; Namespace FStar.Stubs.Reflection.Types
(assert
 (! ;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
     (FStar.Stubs.Reflection.Types.name @u0)
     (Prims.list U_zero Prims.string))
    :pattern
     (;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
      (FStar.Stubs.Reflection.Types.name @u0))
    :qid equation_FStar.Stubs.Reflection.Types.name))
  :named equation_FStar.Stubs.Reflection.Types.name))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.env; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.env (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.env))
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
; string inversion
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Prims.string) (is-BoxString @x1))
    :pattern ((HasTypeFuel @u0 @x1 Prims.string))
    :qid string_inversion))
  :named string_inversion))
; string typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 FString))
   (! (HasType (BoxString @u0) Prims.string) :pattern ((BoxString @u0)) :qid string_typing))
  :named string_typing))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.env; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.env (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.env))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.name; Namespace FStar.Stubs.Reflection.Types
(assert
 (! ;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Stubs.Reflection.Types.name @u0) Prims.eqtype)
    :pattern ((FStar.Stubs.Reflection.Types.name @u0))
    :qid typing_FStar.Stubs.Reflection.Types.name))
  :named typing_FStar.Stubs.Reflection.Types.name))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_fv; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(58,4-58,14); use=FStar.Stubs.Reflection.V2.Builtins.fsti(58,4-58,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.fv)
     (HasType
      (FStar.Stubs.Reflection.V2.Builtins.inspect_fv @x0)
      (FStar.Stubs.Reflection.Types.name Dummy_value)))
    :pattern ((FStar.Stubs.Reflection.V2.Builtins.inspect_fv @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Builtins.inspect_fv))
  :named typing_FStar.Stubs.Reflection.V2.Builtins.inspect_fv))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.lookup_typ; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(126,4-126,14); use=FStar.Stubs.Reflection.V2.Builtins.fsti(126,4-126,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Stubs.Reflection.Types.env)
      (HasType @x1 (FStar.Stubs.Reflection.Types.name Dummy_value)))
     (HasType
      (FStar.Stubs.Reflection.V2.Builtins.lookup_typ @x0 @x1)
      (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.sigelt)))
    :pattern ((FStar.Stubs.Reflection.V2.Builtins.lookup_typ @x0 @x1))
    :qid typing_FStar.Stubs.Reflection.V2.Builtins.lookup_typ))
  :named typing_FStar.Stubs.Reflection.V2.Builtins.lookup_typ))
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: bool -> prop
(declare-fun Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2 () Term)
; kinding_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2 (Tm_type U_zero))
  :named kinding_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(143,33-143,37); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
; interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(143,33-143,37); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
     (and
      ;; def=FStar.Tactics.Typeclasses.fst(143,33-143,37); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.bool) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))

; _: option sigelt -> prop
(declare-fun Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7 () Term)
; kinding_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7 (Tm_type U_zero))
  :named kinding_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(126,43-126,56); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))
; interpretation_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(126,43-126,56); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7)
     (and
      ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(126,43-126,56); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.sigelt))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))

; Encoding query formula : forall (f: FStar.Stubs.Reflection.Types.fv).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.bool -> Prims.prop)).
;     (forall (r: Prims.bool). p r) ==>
;     (forall (k: (_: Prims.bool -> Prims.prop)).
;         (forall (r: Prims.bool). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (k:
;             (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.sigelt -> Prims.prop)).
;             (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.sigelt).
;                 {:pattern Prims.guard_free (k r)}
;                 (forall (k: (_: Prims.bool -> Prims.prop)).
;                     (forall (r: Prims.bool). {:pattern Prims.guard_free (k r)} k r) ==>
;                     ~(None? r) /\ ~(Some? r) ==> Prims.l_False) ==>
;                 k r) ==>
;             (forall (r: FStar.Stubs.Reflection.Types.env).
;                 k (FStar.Stubs.Reflection.V2.Builtins.lookup_typ r
;                       (FStar.Stubs.Reflection.V2.Builtins.inspect_fv f)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_class_name’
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
      (HasType @x0 FStar.Stubs.Reflection.Types.fv)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.bool))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7)
                ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
                (forall ((@x4 Term))
                 (! (implies
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
                       (forall ((@x6 Term))
                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
                          (ApplyTT @x5 @x6))
                         :pattern ((ApplyTT @x5 @x6))
                         :qid @query.8))
                       ;; def=FStar.Tactics.Typeclasses.fst(144,6-144,8); use=FStar.Tactics.Typeclasses.fst(145,8-145,10)
                       (not
                        ;; def=FStar.Tactics.Typeclasses.fst(144,6-144,8); use=FStar.Tactics.Typeclasses.fst(145,8-145,10)
                        (BoxBool_proj_0
                         (FStar.Pervasives.Native.uu___is_None
                          U_zero
                          FStar.Stubs.Reflection.Types.sigelt
                          @x4)))
                       ;; def=FStar.Tactics.Typeclasses.fst(144,6-144,8); use=FStar.Tactics.Typeclasses.fst(145,8-145,10)
                       (not
                        ;; def=FStar.Tactics.Typeclasses.fst(144,6-144,8); use=FStar.Tactics.Typeclasses.fst(145,8-145,10)
                        (BoxBool_proj_0
                         (FStar.Pervasives.Native.uu___is_Some
                          U_zero
                          FStar.Stubs.Reflection.Types.sigelt
                          @x4))))
                      label_2)
                     :qid @query.7))
                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
                   (Valid
                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
                    (ApplyTT @x3 @x4)))
                  :weight 0
                  :pattern ((ApplyTT @x3 @x4))
                  :qid @query.6)))
               ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(144,23-144,30)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 FStar.Stubs.Reflection.Types.env)
                  ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
                  (Valid
                   ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.Typeclasses.fst(143,39-149,65)
                   (ApplyTT
                    @x3
                    (FStar.Stubs.Reflection.V2.Builtins.lookup_typ
                     @x4
                     (FStar.Stubs.Reflection.V2.Builtins.inspect_fv @x0)))))
                 :qid @query.9)))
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

; QUERY ID: (FStar.Tactics.Typeclasses.is_class_name, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: option fv -> prop
(declare-fun Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879 () Term)
; kinding_Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879 (Tm_type U_zero))
  :named kinding_Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(151,32-151,43); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879))
; interpretation_Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(151,32-151,43); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879)
     (and
      ;; def=FStar.Tactics.Typeclasses.fst(151,32-151,43); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.fv))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879))



; Encoding query formula : forall (t: FStar.Tactics.NamedView.term).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.fv -> Prims.prop)).
;     (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.fv). p r) ==>
;     (forall (k: (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.fv -> Prims.prop)).
;         (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.fv).
;             {:pattern Prims.guard_free (k r)}
;             k r) ==>
;         (forall (k:
;             (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.fv -> Prims.prop)).
;             (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.fv).
;                 {:pattern Prims.guard_free (k r)}
;                 (forall (k:
;                     (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.fv -> Prims.prop
;                     )).
;                     (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.fv).
;                         {:pattern Prims.guard_free (k r)}
;                         k r) ==>
;                     ~(None? r) /\ ~(Some? r) ==> Prims.l_False) ==>
;                 k r) ==>
;             (forall (r: FStar.Tactics.NamedView.term)
;                 (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.fv).
;                 k r)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let class_of_typ’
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
      (HasType @x0 FStar.Tactics.NamedView.term)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
          (forall ((@x2 Term))
           (! (implies
             (or
              label_1
              (HasType @x2 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.fv)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879)
                ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
                (forall ((@x4 Term))
                 (! (implies
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Tm_arrow_6f8b93b6aaf4f5d7c2823b68fc93a879)
                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
                       (forall ((@x6 Term))
                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
                          (ApplyTT @x5 @x6))
                         :pattern ((ApplyTT @x5 @x6))
                         :qid @query.8))
                       ;; def=FStar.Tactics.Typeclasses.fst(152,8-152,27); use=FStar.Tactics.Typeclasses.fst(152,8-152,27)
                       (not
                        ;; def=FStar.Tactics.Typeclasses.fst(152,8-152,27); use=FStar.Tactics.Typeclasses.fst(152,8-152,27)
                        (BoxBool_proj_0
                         (FStar.Pervasives.Native.uu___is_None
                          U_zero
                          FStar.Stubs.Reflection.Types.fv
                          @x4)))
                       ;; def=FStar.Tactics.Typeclasses.fst(152,8-152,27); use=FStar.Tactics.Typeclasses.fst(152,8-152,27)
                       (not
                        ;; def=FStar.Tactics.Typeclasses.fst(152,8-152,27); use=FStar.Tactics.Typeclasses.fst(152,8-152,27)
                        (BoxBool_proj_0
                         (FStar.Pervasives.Native.uu___is_Some
                          U_zero
                          FStar.Stubs.Reflection.Types.fv
                          @x4))))
                      label_2)
                     :qid @query.7))
                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
                   (Valid
                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(152,2-164,26)
                    (ApplyTT @x3 @x4)))
                  :weight 0
                  :pattern ((ApplyTT @x3 @x4))
                  :qid @query.6)))
               ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(152,17-152,24)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 FStar.Tactics.NamedView.term)
                  ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(152,8-152,15)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType
                      @x5
                      (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.fv))
                     ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(152,8-152,15)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(152,8-152,15)
                      (ApplyTT @x3 @x5)))
                    :qid @query.10)))
                 :qid @query.9)))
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

; QUERY ID: (FStar.Tactics.Typeclasses.class_of_typ, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: bool -> prop
(declare-fun Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2 () Term)
; kinding_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2 (Tm_type U_zero))
  :named kinding_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(166,47-166,51); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
; interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(166,47-166,51); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
     (and
      ;; def=FStar.Tactics.Typeclasses.fst(166,47-166,51); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.bool) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))


; Encoding query formula : forall (cfv: FStar.Stubs.Reflection.Types.fv) (t: FStar.Tactics.NamedView.term).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.bool -> Prims.prop)).
;     (forall (r: Prims.bool). p r) ==>
;     (forall (k: (_: Prims.bool -> Prims.prop)).
;         (forall (r: Prims.bool). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.fv)
;             (k: (_: Prims.bool -> Prims.prop)).
;             (forall (r: Prims.bool). {:pattern Prims.guard_free (k r)} k r) ==>
;             (forall (k: Prims.pure_post Prims.bool).
;                 (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;                 ~(None? r) /\ ~(Some? r) ==> Prims.l_False)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let type_matches_class’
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
      (and (HasType @x0 FStar.Stubs.Reflection.Types.fv) (HasType @x1 FStar.Tactics.NamedView.term))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
          (forall ((@x3 Term))
           (! (implies
             (or label_1 (HasType @x3 Prims.bool))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
             (forall ((@x4 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
                (ApplyTT @x3 @x4))
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(167,8-167,20)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.fv))
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
                   (forall ((@x6 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
                      (ApplyTT @x5 @x6))
                     :pattern ((ApplyTT @x5 @x6))
                     :qid @query.7)))
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (Prims.pure_post U_zero Prims.bool))
                      ;; def=Prims.fst(368,29-368,90); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
                      (forall ((@x7 Term))
                       (! ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
                        (Valid
                         ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.Typeclasses.fst(167,2-169,27)
                         (ApplyTT @x6 @x7))
                        :pattern ((ApplyTT @x6 @x7))
                        :qid @query.9))
                      ;; def=FStar.Tactics.Typeclasses.fst(167,8-167,22); use=FStar.Tactics.Typeclasses.fst(167,8-167,22)
                      (not
                       ;; def=FStar.Tactics.Typeclasses.fst(167,8-167,22); use=FStar.Tactics.Typeclasses.fst(167,8-167,22)
                       (BoxBool_proj_0
                        (FStar.Pervasives.Native.uu___is_None
                         U_zero
                         FStar.Stubs.Reflection.Types.fv
                         @x4)))
                      ;; def=FStar.Tactics.Typeclasses.fst(167,8-167,22); use=FStar.Tactics.Typeclasses.fst(167,8-167,22)
                      (not
                       ;; def=FStar.Tactics.Typeclasses.fst(167,8-167,22); use=FStar.Tactics.Typeclasses.fst(167,8-167,22)
                       (BoxBool_proj_0
                        (FStar.Pervasives.Native.uu___is_Some
                         U_zero
                         FStar.Stubs.Reflection.Types.fv
                         @x4))))
                     label_2)
                    :qid @query.8)))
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

; QUERY ID: (FStar.Tactics.Typeclasses.type_matches_class, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: list glb_entry -> prop
(declare-fun Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c () Term)
; kinding_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c (Tm_type U_zero))
  :named kinding_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(171,48-171,64); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))
; interpretation_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(171,48-171,64); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
     (and
      ;; def=FStar.Tactics.Typeclasses.fst(171,48-171,64); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Prims.list U_zero FStar.Tactics.Typeclasses.glb_entry))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c))











; Encoding query formula : forall (all_glb: Prims.list FStar.Stubs.Reflection.Types.sigelt).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.list FStar.Tactics.Typeclasses.glb_entry -> Prims.prop)).
;     (forall (r: Prims.list FStar.Tactics.Typeclasses.glb_entry). p r) ==>
;     (forall (k: (_: Prims.list FStar.Tactics.Typeclasses.glb_entry -> Prims.prop)).
;         (forall (r: Prims.list FStar.Tactics.Typeclasses.glb_entry).
;             {:pattern Prims.guard_free (k r)}
;             k r) ==>
;         (forall (k: (_: Prims.list FStar.Tactics.Typeclasses.glb_entry -> Prims.prop)).
;             (forall (r: Prims.list FStar.Tactics.Typeclasses.glb_entry).
;                 {:pattern Prims.guard_free (k r)}
;                 k r) ==>
;             (forall (se: FStar.Stubs.Reflection.Types.sigelt).
;                 (* - Could not prove post-condition *)
;                 forall (p: (_: Prims.list FStar.Tactics.Typeclasses.glb_entry -> Prims.prop)).
;                   (forall (r: Prims.list FStar.Tactics.Typeclasses.glb_entry). p r) ==>
;                   (forall (k: (_: Prims.list FStar.Tactics.Typeclasses.glb_entry -> Prims.prop)).
;                       (forall (r: Prims.list FStar.Tactics.Typeclasses.glb_entry).
;                           {:pattern Prims.guard_free (k r)}
;                           k r) ==>
;                       (forall (r: FStar.Tactics.Typeclasses.glb_inst)
;                           (k: (_: Prims.list FStar.Tactics.Typeclasses.glb_entry -> Prims.prop)).
;                           (forall (r: Prims.list FStar.Tactics.Typeclasses.glb_entry).
;                               {:pattern Prims.guard_free (k r)}
;                               k r) ==>
;                           (forall (r:
;                               FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term)
;                               (k: (_: Prims.list FStar.Tactics.Typeclasses.glb_entry -> Prims.prop))
;                             .
;                               (forall (r: Prims.list FStar.Tactics.Typeclasses.glb_entry).
;                                   {:pattern Prims.guard_free (k r)}
;                                   k r) ==>
;                               (~(None? r) /\ ~(Some? r) ==> Prims.l_False) /\
;                               (forall (k:
;                                   (_: Prims.list FStar.Tactics.Typeclasses.glb_entry -> Prims.prop))
;                                 .
;                                   (forall (r: Prims.list FStar.Tactics.Typeclasses.glb_entry).
;                                       {:pattern Prims.guard_free (k r)}
;                                       k r) ==>
;                                   ~(None? r) ==>
;                                   (forall (x: FStar.Stubs.Reflection.Types.term)
;                                       (k:
;                                       (_: Prims.list FStar.Tactics.Typeclasses.glb_entry
;                                           -> Prims.prop)).
;                                       (forall (r: Prims.list FStar.Tactics.Typeclasses.glb_entry).
;                                           {:pattern Prims.guard_free (k r)}
;                                           k r) ==>
;                                       r == FStar.Pervasives.Native.Some x ==>
;                                       (forall (k:
;                                           (_: Prims.list FStar.Tactics.Typeclasses.glb_entry
;                                               -> Prims.prop)).
;                                           (forall (r:
;                                               Prims.list FStar.Tactics.Typeclasses.glb_entry).
;                                               {:pattern Prims.guard_free (k r)}
;                                               k r) ==>
;                                           (forall (r: Prims.list FStar.Stubs.Reflection.Types.term)
;                                               (k:
;                                               (_: Prims.list FStar.Tactics.Typeclasses.glb_entry
;                                                   -> Prims.prop)).
;                                               (forall (r:
;                                                   Prims.list FStar.Tactics.Typeclasses.glb_entry).
;                                                   {:pattern Prims.guard_free (k r)}
;                                                   k r) ==>
;                                               (forall (r:
;                                                   FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.fv
;                                                   )
;                                                   (k:
;                                                   (_: Prims.list FStar.Tactics.Typeclasses.glb_entry
;                                                       -> Prims.prop)).
;                                                   (forall (r:
;                                                       Prims.list FStar.Tactics.Typeclasses.glb_entry)
;                                                     .
;                                                       {:pattern Prims.guard_free (k r)}
;                                                       k r) ==>
;                                                   (forall (k:
;                                                       Prims.pure_post (Prims.list FStar.Tactics.Typeclasses.glb_entry
;                                                           )).
;                                                       (forall (x:
;                                                           Prims.list FStar.Tactics.Typeclasses.glb_entry
;                                                           ).
;                                                           {:pattern Prims.guard_free (k x)}
;                                                           k x) ==>
;                                                       ~(None? r) /\ ~(Some? r) ==> Prims.l_False))))
;                                   ))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let build_glb_map’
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
      (HasType @x0 (Prims.list U_zero FStar.Stubs.Reflection.Types.sigelt))
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 (Prims.list U_zero FStar.Tactics.Typeclasses.glb_entry)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
                ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                (forall ((@x4 Term))
                 (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                  (Valid
                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                   (ApplyTT @x3 @x4))
                  :pattern ((ApplyTT @x3 @x4))
                  :qid @query.6)))
               ;; def=FStar.Tactics.Typeclasses.fst(171,66-193,14); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 FStar.Stubs.Reflection.Types.sigelt)
                  ;; def=FStar.Tactics.Typeclasses.fst(171,66-193,14); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
                      ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                      (forall ((@x6 Term))
                       (! (implies
                         (or
                          label_2
                          (HasType @x6 (Prims.list U_zero FStar.Tactics.Typeclasses.glb_entry)))
                         ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                          (ApplyTT @x5 @x6)))
                        :pattern
                         (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                          (Valid
                           ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                           (ApplyTT @x5 @x6)))
                        :qid @query.9)))
                     ;; def=FStar.Tactics.Typeclasses.fst(171,66-193,14); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
                         ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                         (forall ((@x7 Term))
                          (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                           (Valid
                            ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                            (ApplyTT @x6 @x7))
                           :pattern ((ApplyTT @x6 @x7))
                           :qid @query.11)))
                        ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(179,16-179,30)
                        (forall ((@x7 Term))
                         (! (implies
                           (HasType @x7 FStar.Tactics.Typeclasses.glb_inst)
                           ;; def=FStar.Tactics.Typeclasses.fst(171,66-193,14); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                           (forall ((@x8 Term))
                            (! (implies
                              (and
                               (HasType @x8 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
                               ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                               (forall ((@x9 Term))
                                (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                 (Valid
                                  ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                  (ApplyTT @x8 @x9))
                                 :pattern ((ApplyTT @x8 @x9))
                                 :qid @query.14)))
                              ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(181,6-184,22)
                              (forall ((@x9 Term))
                               (! (implies
                                 (HasType
                                  @x9
                                  (FStar.Pervasives.Native.option
                                   U_zero
                                   FStar.Stubs.Reflection.Types.term))
                                 ;; def=FStar.Tactics.Typeclasses.fst(171,66-193,14); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                                 (forall ((@x10 Term))
                                  (! (implies
                                    (and
                                     (HasType @x10 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
                                     ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                     (forall ((@x11 Term))
                                      (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                       (Valid
                                        ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                        (ApplyTT @x10 @x11))
                                       :pattern ((ApplyTT @x10 @x11))
                                       :qid @query.17)))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                    (and
                                     (implies
                                      ;; def=FStar.Tactics.Typeclasses.fst(180,8-180,11); use=FStar.Tactics.Typeclasses.fst(186,10-186,13)
                                      (and
                                       ;; def=FStar.Tactics.Typeclasses.fst(180,8-180,11); use=FStar.Tactics.Typeclasses.fst(186,10-186,13)
                                       (not
                                        ;; def=FStar.Tactics.Typeclasses.fst(180,8-180,11); use=FStar.Tactics.Typeclasses.fst(186,10-186,13)
                                        (BoxBool_proj_0
                                         (FStar.Pervasives.Native.uu___is_None
                                          U_zero
                                          FStar.Stubs.Reflection.Types.term
                                          @x9)))
                                       ;; def=FStar.Tactics.Typeclasses.fst(180,8-180,11); use=FStar.Tactics.Typeclasses.fst(186,10-186,13)
                                       (not
                                        ;; def=FStar.Tactics.Typeclasses.fst(180,8-180,11); use=FStar.Tactics.Typeclasses.fst(186,10-186,13)
                                        (BoxBool_proj_0
                                         (FStar.Pervasives.Native.uu___is_Some
                                          U_zero
                                          FStar.Stubs.Reflection.Types.term
                                          @x9))))
                                      label_3)
                                     ;; def=FStar.Tactics.Typeclasses.fst(171,66-193,14); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                                     (forall ((@x11 Term))
                                      (! (implies
                                        (and
                                         (HasType @x11 Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
                                         ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                         (forall ((@x12 Term))
                                          (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                           (Valid
                                            ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                            (ApplyTT @x11 @x12))
                                           :pattern ((ApplyTT @x11 @x12))
                                           :qid @query.19))
                                         ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                         (not
                                          ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                          (BoxBool_proj_0
                                           (FStar.Pervasives.Native.uu___is_None
                                            U_zero
                                            FStar.Stubs.Reflection.Types.term
                                            @x9))))
                                        ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                        (forall ((@x12 Term))
                                         (! (implies
                                           (HasType @x12 FStar.Stubs.Reflection.Types.term)
                                           ;; def=FStar.Tactics.Typeclasses.fst(171,66-193,14); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                                           (forall ((@x13 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x13
                                                Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
                                               ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                               (forall ((@x14 Term))
                                                (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                 (Valid
                                                  ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                  (ApplyTT @x13 @x14))
                                                 :pattern ((ApplyTT @x13 @x14))
                                                 :qid @query.22))
                                               ;; def=FStar.Tactics.Typeclasses.fst(180,8-188,14); use=FStar.Tactics.Typeclasses.fst(186,10-188,14)
                                               (=
                                                @x9
                                                (FStar.Pervasives.Native.Some
                                                 U_zero
                                                 FStar.Stubs.Reflection.Types.term
                                                 @x12)))
                                              ;; def=FStar.Tactics.Typeclasses.fst(171,66-193,14); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                                              (forall ((@x14 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x14
                                                   Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
                                                  ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                  (forall ((@x15 Term))
                                                   (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                    (Valid
                                                     ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                     (ApplyTT @x14 @x15))
                                                    :pattern ((ApplyTT @x14 @x15))
                                                    :qid @query.24)))
                                                 ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(189,18-189,24)
                                                 (forall ((@x15 Term))
                                                  (! (implies
                                                    (HasType
                                                     @x15
                                                     (Prims.list
                                                      U_zero
                                                      FStar.Stubs.Reflection.Types.term))
                                                    ;; def=FStar.Tactics.Typeclasses.fst(171,66-193,14); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                                                    (forall ((@x16 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType
                                                         @x16
                                                         Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
                                                        ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                        (forall ((@x17 Term))
                                                         (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                          (Valid
                                                           ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                           (ApplyTT @x16 @x17))
                                                          :pattern ((ApplyTT @x16 @x17))
                                                          :qid @query.27)))
                                                       ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(190,12-190,24)
                                                       (forall ((@x17 Term))
                                                        (! (implies
                                                          (HasType
                                                           @x17
                                                           (FStar.Pervasives.Native.option
                                                            U_zero
                                                            FStar.Stubs.Reflection.Types.fv))
                                                          ;; def=FStar.Tactics.Typeclasses.fst(171,66-193,14); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                                                          (forall ((@x18 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType
                                                               @x18
                                                               Tm_arrow_09d9a7d19cef72b2da334c7c0b29983c)
                                                              ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                              (forall ((@x19 Term))
                                                               (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                                (Valid
                                                                 ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                                 (ApplyTT @x18 @x19))
                                                                :pattern ((ApplyTT @x18 @x19))
                                                                :qid @query.30)))
                                                             ;; def=FStar.Tactics.Typeclasses.fst(171,66-193,14); use=FStar.Tactics.Typeclasses.fst(171,66-193,14)
                                                             (forall ((@x19 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType
                                                                  @x19
                                                                  (Prims.pure_post
                                                                   U_zero
                                                                   (Prims.list
                                                                    U_zero
                                                                    FStar.Tactics.Typeclasses.glb_entry)))
                                                                 ;; def=Prims.fst(368,29-368,90); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                                 (forall ((@x20 Term))
                                                                  (! ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                                   (Valid
                                                                    ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.Typeclasses.fst(178,46-192,66)
                                                                    (ApplyTT @x19 @x20))
                                                                   :pattern ((ApplyTT @x19 @x20))
                                                                   :qid @query.32))
                                                                 ;; def=FStar.Tactics.Typeclasses.fst(190,12-190,28); use=FStar.Tactics.Typeclasses.fst(190,12-190,28)
                                                                 (not
                                                                  ;; def=FStar.Tactics.Typeclasses.fst(190,12-190,28); use=FStar.Tactics.Typeclasses.fst(190,12-190,28)
                                                                  (BoxBool_proj_0
                                                                   (FStar.Pervasives.Native.uu___is_None
                                                                    U_zero
                                                                    FStar.Stubs.Reflection.Types.fv
                                                                    @x17)))
                                                                 ;; def=FStar.Tactics.Typeclasses.fst(190,12-190,28); use=FStar.Tactics.Typeclasses.fst(190,12-190,28)
                                                                 (not
                                                                  ;; def=FStar.Tactics.Typeclasses.fst(190,12-190,28); use=FStar.Tactics.Typeclasses.fst(190,12-190,28)
                                                                  (BoxBool_proj_0
                                                                   (FStar.Pervasives.Native.uu___is_Some
                                                                    U_zero
                                                                    FStar.Stubs.Reflection.Types.fv
                                                                    @x17))))
                                                                label_4)
                                                               :qid @query.31)))
                                                            :qid @query.29)))
                                                         :qid @query.28)))
                                                      :qid @query.26)))
                                                   :qid @query.25)))
                                                :qid @query.23)))
                                             :qid @query.21)))
                                          :qid @query.20)))
                                       :qid @query.18))))
                                   :qid @query.16)))
                                :qid @query.15)))
                             :qid @query.13)))
                          :qid @query.12)))
                       :qid @query.10)))
                    :qid @query.8)))
                 :qid @query.7)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.Typeclasses.build_glb_map, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Tactics.Typeclasses.Next () Term)
; Constructor base
(declare-fun FStar.Tactics.Typeclasses.Next@base () Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; Discriminator definition
(define-fun is-FStar.Tactics.Typeclasses.Next ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 247) (= __@x0 FStar.Tactics.Typeclasses.Next)))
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
; Constructor base
;;; Fact-ids: Name FStar.Tactics.Typeclasses.Next; Namespace FStar.Tactics.Typeclasses
(assert
 (! (implies
   (is-FStar.Tactics.Typeclasses.Next FStar.Tactics.Typeclasses.Next)
   (= FStar.Tactics.Typeclasses.Next FStar.Tactics.Typeclasses.Next@base))
  :named constructor_base_FStar.Tactics.Typeclasses.Next))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
(push) ;; push{1
; universe local constant
(declare-fun uu___303 () Universe)
; universe local constant
(declare-fun uu___302 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Typeclasses.first (Universe Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Typeclasses.first@tok (Universe Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_39b45f9f4817040980fe7fd181b37179 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(253,19-253,31); use=FStar.Tactics.Typeclasses.fst(253,19-253,31)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Typeclasses.fst(253,19-253,31); use=FStar.Tactics.Typeclasses.fst(253,19-253,31)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_39b45f9f4817040980fe7fd181b37179 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_39b45f9f4817040980fe7fd181b37179 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_39b45f9f4817040980fe7fd181b37179.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_39b45f9f4817040980fe7fd181b37179))
  :named non_total_function_typing_Non_total_Tm_arrow_39b45f9f4817040980fe7fd181b37179))


; Encoding query formula : forall ('a: Type) ('b: Type) (f: (_: 'a -> FStar.Tactics.Effect.Tac 'b)) (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: 'b -> Prims.prop)).
;     (forall (r: 'b). p r) ==>
;     (forall (k: (_: 'b -> Prims.prop)).
;         (forall (r: 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec first’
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
       (HasType @x0 (Tm_type uu___303))
       (HasType @x1 (Tm_type uu___302))
       (HasType @x2 (Non_total_Tm_arrow_39b45f9f4817040980fe7fd181b37179 @x0 @x1))
       (HasType @x3 (Prims.list uu___303 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 uu___302))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(254,4-257,54)
          (forall ((@x5 Term))
           (! (implies
             (or label_1 (HasType @x5 @x1))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(254,4-257,54)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(254,4-257,54)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(254,4-257,54)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(254,4-257,54)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 uu___302))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(254,4-257,54)
             (forall ((@x6 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(254,4-257,54)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(254,4-257,54)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=FStar.Tactics.Typeclasses.fst(253,34-253,35); use=FStar.Tactics.Typeclasses.fst(254,10-254,11)
             (not
              ;; def=FStar.Tactics.Typeclasses.fst(253,34-253,35); use=FStar.Tactics.Typeclasses.fst(254,10-254,11)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___303 @x0 @x3)))
             ;; def=FStar.Tactics.Typeclasses.fst(253,34-253,35); use=FStar.Tactics.Typeclasses.fst(254,10-254,11)
             (not
              ;; def=FStar.Tactics.Typeclasses.fst(253,34-253,35); use=FStar.Tactics.Typeclasses.fst(254,10-254,11)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___303 @x0 @x3))))
            label_2)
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

; QUERY ID: (FStar.Tactics.Typeclasses.first, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.append (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.append.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.flatten (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.flatten.fuel_instrumented (Fuel Universe Term Term) Term)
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
(declare-fun FStar.Stubs.Tactics.Types.tref (Universe Term) Term)
; Constructor
(declare-fun FStar.Tactics.Typeclasses.Mkst_t (Term Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mkst_t_@dbg (Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mkst_t_@fuel (Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mkst_t_@glb (Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mkst_t_@rng (Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mkst_t_@seen (Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mkst_t_@warned_oof (Term) Term)
; Constructor
(declare-fun FStar.Tactics.Typeclasses.Mktc_goal (Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mktc_goal_@args_and_uvars (Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mktc_goal_@c_se (Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mktc_goal_@fundeps (Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mktc_goal_@g (Term) Term)
; Projector
(declare-fun FStar.Tactics.Typeclasses.Mktc_goal_@head_fv (Term) Term)
(declare-fun FStar.Tactics.Typeclasses.__proj__Mktc_goal__item__fundeps (Term) Term)
; Constructor
(declare-fun FStar.Tactics.Typeclasses.st_t () Term)
; Constructor
(declare-fun FStar.Tactics.Typeclasses.tc_goal () Term)
(declare-fun Prims.unit () Term)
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
(define-fun is-FStar.Tactics.Typeclasses.Mkst_t ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 210)
  (=
   __@x0
   (FStar.Tactics.Typeclasses.Mkst_t
    (FStar.Tactics.Typeclasses.Mkst_t_@seen __@x0)
    (FStar.Tactics.Typeclasses.Mkst_t_@glb __@x0)
    (FStar.Tactics.Typeclasses.Mkst_t_@fuel __@x0)
    (FStar.Tactics.Typeclasses.Mkst_t_@rng __@x0)
    (FStar.Tactics.Typeclasses.Mkst_t_@warned_oof __@x0)
    (FStar.Tactics.Typeclasses.Mkst_t_@dbg __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.Typeclasses.Mktc_goal ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 232)
  (=
   __@x0
   (FStar.Tactics.Typeclasses.Mktc_goal
    (FStar.Tactics.Typeclasses.Mktc_goal_@g __@x0)
    (FStar.Tactics.Typeclasses.Mktc_goal_@head_fv __@x0)
    (FStar.Tactics.Typeclasses.Mktc_goal_@c_se __@x0)
    (FStar.Tactics.Typeclasses.Mktc_goal_@fundeps __@x0)
    (FStar.Tactics.Typeclasses.Mktc_goal_@args_and_uvars __@x0)))))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.append.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.flatten; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(143,8-143,15); use=FStar.List.Tot.Base.fst(143,8-143,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.flatten @u0 @x1 @x2)
     (FStar.List.Tot.Base.flatten.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.flatten @u0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.flatten.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.flatten.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.append.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.append.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.flatten; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(143,8-143,15); use=FStar.List.Tot.Base.fst(143,8-143,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.flatten.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (FStar.List.Tot.Base.flatten.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.flatten.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.flatten.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.flatten.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Tactics.Typeclasses.st_t; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkst_t; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(196,5-196,9); use=FStar.Tactics.Typeclasses.fst(196,5-196,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 210 (Term_constr_id (FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Tactics.Typeclasses.Mkst_t))
  :named constructor_distinct_FStar.Tactics.Typeclasses.Mkst_t))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.Typeclasses.tc_goal; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mktc_goal; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(215,5-215,12); use=FStar.Tactics.Typeclasses.fst(215,5-215,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 232 (Term_constr_id (FStar.Tactics.Typeclasses.Mktc_goal @x0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Tactics.Typeclasses.Mktc_goal @x0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Tactics.Typeclasses.Mktc_goal))
  :named constructor_distinct_FStar.Tactics.Typeclasses.Mktc_goal))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.Typeclasses.st_t; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkst_t; Namespace FStar.Tactics.Typeclasses
(assert
 (! (= 204 (Term_constr_id FStar.Tactics.Typeclasses.st_t))
  :named constructor_distinct_FStar.Tactics.Typeclasses.st_t))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.Typeclasses.tc_goal; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mktc_goal; Namespace FStar.Tactics.Typeclasses
(assert
 (! (= 226 (Term_constr_id FStar.Tactics.Typeclasses.tc_goal))
  :named constructor_distinct_FStar.Tactics.Typeclasses.tc_goal))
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
;;; Fact-ids: Name FStar.Tactics.Typeclasses.st_t; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkst_t; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(196,5-196,9); use=FStar.Tactics.Typeclasses.fst(196,5-196,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.Typeclasses.Mkst_t @x1 @x2 @x3 @x4 @x5 @x6)
      FStar.Tactics.Typeclasses.st_t)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero FStar.Tactics.NamedView.term))
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.Typeclasses.glb_entry))
      (HasTypeFuel @u0 @x3 Prims.int)
      (HasTypeFuel @u0 @x4 (FStar.Range.range Dummy_value))
      (HasTypeFuel @u0 @x5 (FStar.Stubs.Tactics.Types.tref U_zero Prims.bool))
      (HasTypeFuel @u0 @x6 Prims.bool)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.Typeclasses.Mkst_t @x1 @x2 @x3 @x4 @x5 @x6)
       FStar.Tactics.Typeclasses.st_t))
    :qid data_elim_FStar.Tactics.Typeclasses.Mkst_t))
  :named data_elim_FStar.Tactics.Typeclasses.Mkst_t))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.Typeclasses.tc_goal; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mktc_goal; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(215,5-215,12); use=FStar.Tactics.Typeclasses.fst(215,5-215,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.Typeclasses.Mktc_goal @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.Typeclasses.tc_goal)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel
       @u0
       @x3
       (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.sigelt))
      (HasTypeFuel @u0 @x4 (FStar.Pervasives.Native.option U_zero (Prims.list U_zero Prims.int)))
      (HasTypeFuel
       @u0
       @x5
       (Prims.list
        U_zero
        (FStar.Pervasives.Native.tuple2 U_zero U_zero FStar.Stubs.Reflection.V2.Data.argv Prims.bool)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.Typeclasses.Mktc_goal @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.Typeclasses.tc_goal))
    :qid data_elim_FStar.Tactics.Typeclasses.Mktc_goal))
  :named data_elim_FStar.Tactics.Typeclasses.Mktc_goal))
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
;;; Fact-ids: Name FStar.Tactics.Typeclasses.st_t; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkst_t; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(196,5-196,9); use=FStar.Tactics.Typeclasses.fst(196,5-196,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero FStar.Tactics.NamedView.term))
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.Typeclasses.glb_entry))
      (HasTypeFuel @u0 @x3 Prims.int)
      (HasTypeFuel @u0 @x4 (FStar.Range.range Dummy_value))
      (HasTypeFuel @u0 @x5 (FStar.Stubs.Tactics.Types.tref U_zero Prims.bool))
      (HasTypeFuel @u0 @x6 Prims.bool))
     (HasTypeFuel
      @u0
      (FStar.Tactics.Typeclasses.Mkst_t @x1 @x2 @x3 @x4 @x5 @x6)
      FStar.Tactics.Typeclasses.st_t))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.Typeclasses.Mkst_t @x1 @x2 @x3 @x4 @x5 @x6)
       FStar.Tactics.Typeclasses.st_t))
    :qid data_typing_intro_FStar.Tactics.Typeclasses.Mkst_t@tok))
  :named data_typing_intro_FStar.Tactics.Typeclasses.Mkst_t@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.Typeclasses.tc_goal; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mktc_goal; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(215,5-215,12); use=FStar.Tactics.Typeclasses.fst(215,5-215,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel
       @u0
       @x3
       (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.sigelt))
      (HasTypeFuel @u0 @x4 (FStar.Pervasives.Native.option U_zero (Prims.list U_zero Prims.int)))
      (HasTypeFuel
       @u0
       @x5
       (Prims.list
        U_zero
        (FStar.Pervasives.Native.tuple2 U_zero U_zero FStar.Stubs.Reflection.V2.Data.argv Prims.bool))))
     (HasTypeFuel
      @u0
      (FStar.Tactics.Typeclasses.Mktc_goal @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.Typeclasses.tc_goal))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.Typeclasses.Mktc_goal @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.Typeclasses.tc_goal))
    :qid data_typing_intro_FStar.Tactics.Typeclasses.Mktc_goal@tok))
  :named data_typing_intro_FStar.Tactics.Typeclasses.Mktc_goal@tok))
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
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.append
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x3))
       (ite
        (is-Prims.Nil @lb5)
        @x4
        (ite
         (is-Prims.Cons @lb5)
         (Prims.Cons
          @u1
          @x2
          (Prims.Cons_@hd @lb5)
          (FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb5) @x4))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.append.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.append.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.flatten
;;; Fact-ids: Name FStar.List.Tot.Base.flatten; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(143,8-143,15); use=FStar.List.Tot.Base.fst(143,8-143,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 (Prims.list @u1 @x2))))
     (=
      (FStar.List.Tot.Base.flatten.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (Prims.Nil @u1 @x2)
        (ite
         (is-Prims.Cons @lb4)
         (FStar.List.Tot.Base.append
          @u1
          @x2
          (Prims.Cons_@hd @lb4)
          (FStar.List.Tot.Base.flatten.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb4)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.flatten.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.flatten.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.flatten.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Tactics.Typeclasses.st_t; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkst_t; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(196,5-196,9); use=FStar.Tactics.Typeclasses.fst(196,5-196,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.Typeclasses.st_t)
     (is-FStar.Tactics.Typeclasses.Mkst_t @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Tactics.Typeclasses.st_t))
    :qid fuel_guarded_inversion_FStar.Tactics.Typeclasses.st_t))
  :named fuel_guarded_inversion_FStar.Tactics.Typeclasses.st_t))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.Typeclasses.tc_goal; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mktc_goal; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(215,5-215,12); use=FStar.Tactics.Typeclasses.fst(215,5-215,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.Typeclasses.tc_goal)
     (is-FStar.Tactics.Typeclasses.Mktc_goal @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Tactics.Typeclasses.tc_goal))
    :qid fuel_guarded_inversion_FStar.Tactics.Typeclasses.tc_goal))
  :named fuel_guarded_inversion_FStar.Tactics.Typeclasses.tc_goal))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.argv; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.argv (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.argv))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.aqualv (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.aqualv@tok))
;;; Fact-ids: Name FStar.Tactics.Typeclasses.st_t; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkst_t; Namespace FStar.Tactics.Typeclasses
(assert
 (! (HasType FStar.Tactics.Typeclasses.st_t (Tm_type U_zero))
  :named kinding_FStar.Tactics.Typeclasses.st_t@tok))
;;; Fact-ids: Name FStar.Tactics.Typeclasses.tc_goal; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mktc_goal; Namespace FStar.Tactics.Typeclasses
(assert
 (! (HasType FStar.Tactics.Typeclasses.tc_goal (Tm_type U_zero))
  :named kinding_FStar.Tactics.Typeclasses.tc_goal@tok))
; Lemma: FStar.List.Tot.Properties.precedes_append_cons_r
;;; Fact-ids: Name FStar.List.Tot.Properties.precedes_append_cons_r; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Prims.list @u0 @x1)))
     ;; def=FStar.List.Tot.Properties.fsti(750,11-750,37); use=FStar.List.Tot.Properties.fsti(750,11-750,37)
     (Valid
      ;; def=FStar.List.Tot.Properties.fsti(750,11-750,37); use=FStar.List.Tot.Properties.fsti(750,11-750,37)
      (Prims.precedes
       @u0
       @u0
       @x1
       (Prims.list @u0 @x1)
       @x3
       (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u0 @x1 @x2 (Prims.Cons @u0 @x1 @x3 @x4)))))
    :pattern
     ((Prims.precedes
       @u0
       @u0
       @x1
       (Prims.list @u0 @x1)
       @x3
       (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u0 @x1 @x2 (Prims.Cons @u0 @x1 @x3 @x4))))
    :qid lemma_FStar.List.Tot.Properties.precedes_append_cons_r))
  :named lemma_FStar.List.Tot.Properties.precedes_append_cons_r))
; Projector equation
;;; Fact-ids: Name FStar.Tactics.Typeclasses.__proj__Mktc_goal__item__fundeps; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(222,2-222,9); use=FStar.Tactics.Typeclasses.fst(222,2-222,9)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.Typeclasses.__proj__Mktc_goal__item__fundeps @x0)
     (FStar.Tactics.Typeclasses.Mktc_goal_@fundeps @x0))
    :pattern ((FStar.Tactics.Typeclasses.__proj__Mktc_goal__item__fundeps @x0))
    :qid proj_equation_FStar.Tactics.Typeclasses.Mktc_goal_@fundeps))
  :named proj_equation_FStar.Tactics.Typeclasses.Mktc_goal_@fundeps))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0 (FStar.Stubs.Reflection.V2.Data.Q_Meta @x0)) @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Q_Meta @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.st_t; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkst_t; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(196,5-196,9); use=FStar.Tactics.Typeclasses.fst(196,5-196,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mkst_t_@dbg
      (FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mkst_t_@dbg))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mkst_t_@dbg))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.st_t; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkst_t; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(196,5-196,9); use=FStar.Tactics.Typeclasses.fst(196,5-196,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mkst_t_@fuel
      (FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5))
     @x2)
    :pattern ((FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mkst_t_@fuel))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mkst_t_@fuel))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.st_t; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkst_t; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(196,5-196,9); use=FStar.Tactics.Typeclasses.fst(196,5-196,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mkst_t_@glb
      (FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5))
     @x1)
    :pattern ((FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mkst_t_@glb))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mkst_t_@glb))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.st_t; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkst_t; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(196,5-196,9); use=FStar.Tactics.Typeclasses.fst(196,5-196,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mkst_t_@rng
      (FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5))
     @x3)
    :pattern ((FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mkst_t_@rng))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mkst_t_@rng))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.st_t; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkst_t; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(196,5-196,9); use=FStar.Tactics.Typeclasses.fst(196,5-196,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mkst_t_@seen
      (FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5))
     @x0)
    :pattern ((FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mkst_t_@seen))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mkst_t_@seen))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.st_t; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkst_t; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(196,5-196,9); use=FStar.Tactics.Typeclasses.fst(196,5-196,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mkst_t_@warned_oof
      (FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5))
     @x4)
    :pattern ((FStar.Tactics.Typeclasses.Mkst_t @x0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mkst_t_@warned_oof))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mkst_t_@warned_oof))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.tc_goal; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mktc_goal; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(215,5-215,12); use=FStar.Tactics.Typeclasses.fst(215,5-215,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mktc_goal_@args_and_uvars
      (FStar.Tactics.Typeclasses.Mktc_goal @x0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((FStar.Tactics.Typeclasses.Mktc_goal @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mktc_goal_@args_and_uvars))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mktc_goal_@args_and_uvars))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.tc_goal; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mktc_goal; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(215,5-215,12); use=FStar.Tactics.Typeclasses.fst(215,5-215,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mktc_goal_@c_se
      (FStar.Tactics.Typeclasses.Mktc_goal @x0 @x1 @x2 @x3 @x4))
     @x2)
    :pattern ((FStar.Tactics.Typeclasses.Mktc_goal @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mktc_goal_@c_se))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mktc_goal_@c_se))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.tc_goal; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mktc_goal; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(215,5-215,12); use=FStar.Tactics.Typeclasses.fst(215,5-215,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mktc_goal_@fundeps
      (FStar.Tactics.Typeclasses.Mktc_goal @x0 @x1 @x2 @x3 @x4))
     @x3)
    :pattern ((FStar.Tactics.Typeclasses.Mktc_goal @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mktc_goal_@fundeps))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mktc_goal_@fundeps))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.tc_goal; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mktc_goal; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(215,5-215,12); use=FStar.Tactics.Typeclasses.fst(215,5-215,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mktc_goal_@g
      (FStar.Tactics.Typeclasses.Mktc_goal @x0 @x1 @x2 @x3 @x4))
     @x0)
    :pattern ((FStar.Tactics.Typeclasses.Mktc_goal @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mktc_goal_@g))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mktc_goal_@g))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.Typeclasses.tc_goal; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mktc_goal; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(215,5-215,12); use=FStar.Tactics.Typeclasses.fst(215,5-215,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.Typeclasses.Mktc_goal_@head_fv
      (FStar.Tactics.Typeclasses.Mktc_goal @x0 @x1 @x2 @x3 @x4))
     @x1)
    :pattern ((FStar.Tactics.Typeclasses.Mktc_goal @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.Typeclasses.Mktc_goal_@head_fv))
  :named projection_inverse_FStar.Tactics.Typeclasses.Mktc_goal_@head_fv))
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
;;; Fact-ids: Name FStar.Tactics.Typeclasses.st_t; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mkst_t; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(196,5-196,9); use=FStar.Tactics.Typeclasses.fst(196,5-196,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.Typeclasses.Mkst_t @x1 @x2 @x3 @x4 @x5 @x6)
      FStar.Tactics.Typeclasses.st_t)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.Typeclasses.Mkst_t @x1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.Typeclasses.Mkst_t @x1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.Typeclasses.Mkst_t @x1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Tactics.Typeclasses.Mkst_t @x1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Tactics.Typeclasses.Mkst_t @x1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Tactics.Typeclasses.Mkst_t @x1 @x2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.Typeclasses.Mkst_t @x1 @x2 @x3 @x4 @x5 @x6)
       FStar.Tactics.Typeclasses.st_t))
    :qid subterm_ordering_FStar.Tactics.Typeclasses.Mkst_t))
  :named subterm_ordering_FStar.Tactics.Typeclasses.Mkst_t))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.Typeclasses.tc_goal; Namespace FStar.Tactics.Typeclasses; Name FStar.Tactics.Typeclasses.Mktc_goal; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(215,5-215,12); use=FStar.Tactics.Typeclasses.fst(215,5-215,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.Typeclasses.Mktc_goal @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.Typeclasses.tc_goal)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.Typeclasses.Mktc_goal @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.Typeclasses.Mktc_goal @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.Typeclasses.Mktc_goal @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Tactics.Typeclasses.Mktc_goal @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Tactics.Typeclasses.Mktc_goal @x1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.Typeclasses.Mktc_goal @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.Typeclasses.tc_goal))
    :qid subterm_ordering_FStar.Tactics.Typeclasses.Mktc_goal))
  :named subterm_ordering_FStar.Tactics.Typeclasses.Mktc_goal))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (Prims.list @u1 @x2)))
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.flatten; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(143,8-143,15); use=FStar.List.Tot.Base.fst(143,8-143,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 (Prims.list @u1 @x2))))
     (HasType (FStar.List.Tot.Base.flatten.fuel_instrumented @u0 @u1 @x2 @x3) (Prims.list @u1 @x2)))
    :pattern ((FStar.List.Tot.Base.flatten.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.flatten.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.flatten.fuel_instrumented))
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
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.append))
  :named typing_FStar.List.Tot.Base.append))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.flatten; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(143,8-143,15); use=FStar.List.Tot.Base.fst(143,8-143,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 (Prims.list @u0 @x1))))
     (HasType (FStar.List.Tot.Base.flatten @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.flatten @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.flatten))
  :named typing_FStar.List.Tot.Base.flatten))
; free var typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! ;; def=FStar.Range.fsti(30,4-30,9); use=FStar.Range.fsti(30,4-30,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Range.range @u0) Prims.eqtype)
    :pattern ((FStar.Range.range @u0))
    :qid typing_FStar.Range.range))
  :named typing_FStar.Range.range))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.argv; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.argv (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.argv))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Tactics.Types.tref; Namespace FStar.Stubs.Tactics.Types
(assert
 (! ;; def=FStar.Stubs.Tactics.Types.fsti(69,4-69,8); use=FStar.Stubs.Tactics.Types.fsti(69,4-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Stubs.Tactics.Types.tref @u0 @x1) (Tm_type U_zero)))
    :pattern ((FStar.Stubs.Tactics.Types.tref @u0 @x1))
    :qid typing_FStar.Stubs.Tactics.Types.tref))
  :named typing_FStar.Stubs.Tactics.Types.tref))
; free var typing
;;; Fact-ids: Name FStar.Tactics.Typeclasses.__proj__Mktc_goal__item__fundeps; Namespace FStar.Tactics.Typeclasses
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(222,2-222,9); use=FStar.Tactics.Typeclasses.fst(222,2-222,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.Typeclasses.tc_goal)
     (HasType
      (FStar.Tactics.Typeclasses.__proj__Mktc_goal__item__fundeps @x0)
      (FStar.Pervasives.Native.option U_zero (Prims.list U_zero Prims.int))))
    :pattern ((FStar.Tactics.Typeclasses.__proj__Mktc_goal__item__fundeps @x0))
    :qid typing_FStar.Tactics.Typeclasses.__proj__Mktc_goal__item__fundeps))
  :named typing_FStar.Tactics.Typeclasses.__proj__Mktc_goal__item__fundeps))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_a1abe2423176a2c28a9034cd681c0187 () Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! (HasType Non_total_Tm_arrow_a1abe2423176a2c28a9034cd681c0187 (Tm_type U_unknown))
  :named non_total_function_typing_Non_total_Tm_arrow_a1abe2423176a2c28a9034cd681c0187))
; _: unit -> prop
(declare-fun Tm_arrow_1584e4c87a457f1777a95c06e090cc58 () Term)
; kinding_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_1584e4c87a457f1777a95c06e090cc58 (Tm_type U_zero))
  :named kinding_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(268,90-268,94); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(268,90-268,94); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.Typeclasses.fst(268,90-268,94); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))

; _: list int -> prop
(declare-fun Tm_arrow_68f8329bc16825c6c62637dd69195386 () Term)
; kinding_Tm_arrow_68f8329bc16825c6c62637dd69195386
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_68f8329bc16825c6c62637dd69195386 (Tm_type U_zero))
  :named kinding_Tm_arrow_68f8329bc16825c6c62637dd69195386))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(142,35-142,44); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_68f8329bc16825c6c62637dd69195386)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_68f8329bc16825c6c62637dd69195386))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_68f8329bc16825c6c62637dd69195386))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_68f8329bc16825c6c62637dd69195386))
; interpretation_Tm_arrow_68f8329bc16825c6c62637dd69195386
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(142,35-142,44); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_68f8329bc16825c6c62637dd69195386)
     (and
      ;; def=FStar.List.Tot.Base.fst(142,35-142,44); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Prims.list U_zero Prims.int))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_68f8329bc16825c6c62637dd69195386.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_68f8329bc16825c6c62637dd69195386))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_68f8329bc16825c6c62637dd69195386))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_68f8329bc16825c6c62637dd69195386))













; Encoding query formula : forall (st: FStar.Tactics.Typeclasses.st_t)
;   (g: FStar.Tactics.Typeclasses.tc_goal)
;   (t: FStar.Tactics.NamedView.term)
;   (noinst: Prims.bool)
;   (k: (_: FStar.Tactics.Typeclasses.st_t -> FStar.Tactics.Effect.Tac Prims.unit)).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (k: (_: Prims.list Prims.int -> Prims.prop)).
;             (forall (r: Prims.list Prims.int). {:pattern Prims.guard_free (k r)}
;                 (forall (k: (_: Prims.unit -> Prims.prop)).
;                     (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                     (forall (r: Prims.unit) (k: (_: Prims.unit -> Prims.prop)).
;                         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                         (forall (_: Prims.unit).
;                             (* - Could not prove post-condition *)
;                             forall (p: (_: Prims.unit -> Prims.prop)).
;                               (forall (r: Prims.unit). p r) ==>
;                               (forall (k: (_: Prims.unit -> Prims.prop)).
;                                   (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                                   (forall (k: (_: Prims.unit -> Prims.prop)).
;                                       (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r
;                                       ) ==>
;                                       ~(noinst = true) ==>
;                                       (forall (x: Prims.bool) (k: (_: Prims.unit -> Prims.prop)).
;                                           (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)}
;                                               k r) ==>
;                                           noinst == x ==>
;                                           (forall (k: (_: Prims.unit -> Prims.prop)).
;                                               (forall (r: Prims.unit).
;                                                   {:pattern Prims.guard_free (k r)}
;                                                   k r) ==>
;                                               (forall (k: (_: Prims.unit -> Prims.prop)).
;                                                   (forall (r: Prims.unit).
;                                                       {:pattern Prims.guard_free (k r)}
;                                                       k r) ==>
;                                                   Cons? r = true ==>
;                                                   (forall (k: (_: Prims.unit -> Prims.prop)).
;                                                       (forall (r: Prims.unit).
;                                                           {:pattern Prims.guard_free (k r)}
;                                                           k r) ==>
;                                                       Cons? r == true ==>
;                                                       (forall (k: (_: Prims.unit -> Prims.prop)).
;                                                           (forall (r: Prims.unit).
;                                                               {:pattern Prims.guard_free (k r)}
;                                                               k r) ==>
;                                                           (forall (k: (_: Prims.unit -> Prims.prop))
;                                                             .
;                                                               (forall (r: Prims.unit).
;                                                                   {:pattern Prims.guard_free (k r)}
;                                                                   (forall (k:
;                                                                       (_: Prims.unit -> Prims.prop))
;                                                                     .
;                                                                       (forall (r: Prims.unit).
;                                                                           {:pattern
;                                                                           Prims.guard_free (k r)}
;                                                                           k r) ==>
;                                                                       ~(Some? g.fundeps) ==>
;                                                                       Prims.l_False) ==>
;                                                                   k r) ==>
;                                                               (forall (k:
;                                                                   (_: Prims.unit -> Prims.prop)).
;                                                                   (forall (r: Prims.unit).
;                                                                       {:pattern
;                                                                       Prims.guard_free (k r)}
;                                                                       k r ==> k r) ==>
;                                                                   ~(None? g.fundeps = true) ==>
;                                                                   (forall (b: Prims.bool).
;                                                                       None? g.fundeps == b ==>
;                                                                       (forall (any_result:
;                                                                           Prims.unit).
;                                                                           k any_result)))))))))))))) ==>
;                 k r) ==>
;             (forall (r: Prims.list (Prims.list Prims.int)). k (FStar.List.Tot.Base.flatten r))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let trywith’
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
       (HasType @x0 FStar.Tactics.Typeclasses.st_t)
       (HasType @x1 FStar.Tactics.Typeclasses.tc_goal)
       (HasType @x2 FStar.Tactics.NamedView.term)
       (HasType @x3 Prims.bool)
       (HasType @x4 Non_total_Tm_arrow_a1abe2423176a2c28a9034cd681c0187))
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
          (forall ((@x6 Term))
           (! (implies
             (or label_1 (HasType @x6 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
             (forall ((@x7 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                (ApplyTT @x6 @x7))
               :pattern ((ApplyTT @x6 @x7))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Tm_arrow_68f8329bc16825c6c62637dd69195386)
                ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                (forall ((@x8 Term))
                 (! (implies
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                       (forall ((@x10 Term))
                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                          (ApplyTT @x9 @x10))
                         :pattern ((ApplyTT @x9 @x10))
                         :qid @query.8)))
                      ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(276,2-276,7)
                      (forall ((@x10 Term))
                       (! (implies
                         (HasType @x10 Prims.unit)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType @x11 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                             (forall ((@x12 Term))
                              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                               (Valid
                                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                                (ApplyTT @x11 @x12))
                               :pattern ((ApplyTT @x11 @x12))
                               :qid @query.11)))
                            ;; def=FStar.Tactics.Typeclasses.fst(268,96-303,9); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                            (forall ((@x12 Term))
                             (! (implies
                               (HasType @x12 Prims.unit)
                               ;; def=FStar.Tactics.Typeclasses.fst(268,96-303,9); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                               (forall ((@x13 Term))
                                (! (implies
                                  (and
                                   (HasType @x13 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                   ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                   (forall ((@x14 Term))
                                    (! (implies
                                      (or label_2 (HasType @x14 Prims.unit))
                                      ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                      (Valid
                                       ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                       (ApplyTT @x13 @x14)))
                                     :pattern
                                      (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                       (Valid
                                        ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                        (ApplyTT @x13 @x14)))
                                     :qid @query.14)))
                                  ;; def=FStar.Tactics.Typeclasses.fst(268,96-303,9); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                                  (forall ((@x14 Term))
                                   (! (implies
                                     (and
                                      (HasType @x14 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                      ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                      (forall ((@x15 Term))
                                       (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                        (Valid
                                         ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                         (ApplyTT @x14 @x15))
                                        :pattern ((ApplyTT @x14 @x15))
                                        :qid @query.16)))
                                     ;; def=FStar.Tactics.Typeclasses.fst(268,96-303,9); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                                     (forall ((@x15 Term))
                                      (! (implies
                                        (and
                                         (HasType @x15 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                         ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                         (forall ((@x16 Term))
                                          (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                           (Valid
                                            ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                            (ApplyTT @x15 @x16))
                                           :pattern ((ApplyTT @x15 @x16))
                                           :qid @query.18))
                                         ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                         (not
                                          ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                          (= @x3 (BoxBool true))))
                                        ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                        (forall ((@x16 Term))
                                         (! (implies
                                           (HasType @x16 Prims.bool)
                                           ;; def=FStar.Tactics.Typeclasses.fst(268,96-303,9); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                                           (forall ((@x17 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x17
                                                Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                               ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                               (forall ((@x18 Term))
                                                (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                 (Valid
                                                  ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                  (ApplyTT @x17 @x18))
                                                 :pattern ((ApplyTT @x17 @x18))
                                                 :qid @query.21))
                                               ;; def=FStar.Tactics.Typeclasses.fst(268,46-299,5); use=FStar.Tactics.Typeclasses.fst(278,7-299,5)
                                               (= @x3 @x16))
                                              ;; def=FStar.Tactics.Typeclasses.fst(268,96-303,9); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                                              (forall ((@x18 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x18
                                                   Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                                  ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                  (forall ((@x19 Term))
                                                   (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                    (Valid
                                                     ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                     (ApplyTT @x18 @x19))
                                                    :pattern ((ApplyTT @x18 @x19))
                                                    :qid @query.23)))
                                                 ;; def=FStar.Tactics.Typeclasses.fst(268,96-303,9); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                                                 (forall ((@x19 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType
                                                      @x19
                                                      Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                                     ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                     (forall ((@x20 Term))
                                                      (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                       (Valid
                                                        ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                        (ApplyTT @x19 @x20))
                                                       :pattern ((ApplyTT @x19 @x20))
                                                       :qid @query.25))
                                                     ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                     (=
                                                      (Prims.uu___is_Cons U_zero Prims.int @x8)
                                                      (BoxBool true)))
                                                    ;; def=FStar.Tactics.Typeclasses.fst(268,96-303,9); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                                                    (forall ((@x20 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType
                                                         @x20
                                                         Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                                        ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                        (forall ((@x21 Term))
                                                         (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                          (Valid
                                                           ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                           (ApplyTT @x20 @x21))
                                                          :pattern ((ApplyTT @x20 @x21))
                                                          :qid @query.27))
                                                        ;; def=FStar.Tactics.Typeclasses.fst(283,14-283,35); use=FStar.Tactics.Typeclasses.fst(283,14-283,35)
                                                        (=
                                                         (Prims.uu___is_Cons U_zero Prims.int @x8)
                                                         (BoxBool true)))
                                                       ;; def=FStar.Tactics.Typeclasses.fst(268,96-303,9); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                                                       (forall ((@x21 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType
                                                            @x21
                                                            Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                                           ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                           (forall ((@x22 Term))
                                                            (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                             (Valid
                                                              ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                              (ApplyTT @x21 @x22))
                                                             :pattern ((ApplyTT @x21 @x22))
                                                             :qid @query.29)))
                                                          ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                          (forall ((@x22 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType
                                                               @x22
                                                               Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                                              ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                              (forall ((@x23 Term))
                                                               (! (implies
                                                                 ;; def=FStar.Tactics.Typeclasses.fst(268,96-303,9); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                                                                 (forall ((@x24 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType
                                                                      @x24
                                                                      Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                                                     ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                     (forall ((@x25 Term))
                                                                      (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                       (Valid
                                                                        ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                        (ApplyTT @x24 @x25))
                                                                       :pattern
                                                                        ((ApplyTT @x24 @x25))
                                                                       :qid @query.33))
                                                                     ;; def=FStar.Tactics.Typeclasses.fst(290,10-290,22); use=FStar.Tactics.Typeclasses.fst(290,10-290,22)
                                                                     (not
                                                                      ;; def=FStar.Tactics.Typeclasses.fst(290,10-290,22); use=FStar.Tactics.Typeclasses.fst(290,10-290,22)
                                                                      (BoxBool_proj_0
                                                                       (FStar.Pervasives.Native.uu___is_Some
                                                                        U_zero
                                                                        (Prims.list U_zero Prims.int)
                                                                        (FStar.Tactics.Typeclasses.__proj__Mktc_goal__item__fundeps
                                                                         @x1)))))
                                                                    label_3)
                                                                   :qid @query.32))
                                                                 ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                 (Valid
                                                                  ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                  (ApplyTT @x22 @x23)))
                                                                :weight 0
                                                                :pattern ((ApplyTT @x22 @x23))
                                                                :qid @query.31)))
                                                             ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                             (forall ((@x23 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType
                                                                  @x23
                                                                  Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                                                 ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                 (forall ((@x24 Term))
                                                                  (! (implies
                                                                    ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                    (Valid
                                                                     ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                     (ApplyTT @x22 @x24))
                                                                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                    (Valid
                                                                     ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                     (ApplyTT @x23 @x24)))
                                                                   :weight 0
                                                                   :pattern ((ApplyTT @x23 @x24))
                                                                   :qid @query.35))
                                                                 ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                 (not
                                                                  ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                  (=
                                                                   (FStar.Pervasives.Native.uu___is_None
                                                                    U_zero
                                                                    (Prims.list U_zero Prims.int)
                                                                    (FStar.Tactics.Typeclasses.__proj__Mktc_goal__item__fundeps
                                                                     @x1))
                                                                   (BoxBool true))))
                                                                ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                (forall ((@x24 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType @x24 Prims.bool)
                                                                    ;; def=FStar.Tactics.Typeclasses.fst(287,6-288,81); use=FStar.Tactics.Typeclasses.fst(287,6-288,81)
                                                                    (=
                                                                     (FStar.Pervasives.Native.uu___is_None
                                                                      U_zero
                                                                      (Prims.list U_zero Prims.int)
                                                                      (FStar.Tactics.Typeclasses.__proj__Mktc_goal__item__fundeps
                                                                       @x1))
                                                                     @x24))
                                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                   (forall ((@x25 Term))
                                                                    (! (implies
                                                                      (HasType @x25 Prims.unit)
                                                                      ;; def=FStar.Tactics.Effect.fsti(134,24-134,27); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                      (Valid
                                                                       ;; def=FStar.Tactics.Effect.fsti(134,24-134,27); use=FStar.Tactics.Typeclasses.fst(278,4-299,5)
                                                                       (ApplyTT @x23 @x25)))
                                                                     :qid @query.37)))
                                                                  :qid @query.36)))
                                                               :qid @query.34)))
                                                            :qid @query.30)))
                                                         :qid @query.28)))
                                                      :qid @query.26)))
                                                   :qid @query.24)))
                                                :qid @query.22)))
                                             :qid @query.20)))
                                          :qid @query.19)))
                                       :qid @query.17)))
                                    :qid @query.15)))
                                 :qid @query.13)))
                              :qid @query.12)))
                           :qid @query.10)))
                        :qid @query.9)))
                     :qid @query.7))
                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                   (Valid
                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                    (ApplyTT @x7 @x8)))
                  :weight 0
                  :pattern ((ApplyTT @x7 @x8))
                  :qid @query.6)))
               ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(275,49-275,53)
               (forall ((@x8 Term))
                (! (implies
                  (HasType @x8 (Prims.list U_zero (Prims.list U_zero Prims.int)))
                  ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                  (Valid
                   ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.Typeclasses.fst(268,96-303,9)
                   (ApplyTT @x7 (FStar.List.Tot.Base.flatten U_zero Prims.int @x8))))
                 :qid @query.38)))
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

; QUERY ID: (FStar.Tactics.Typeclasses.trywith, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_a1abe2423176a2c28a9034cd681c0187 () Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! (HasType Non_total_Tm_arrow_a1abe2423176a2c28a9034cd681c0187 (Tm_type U_unknown))
  :named non_total_function_typing_Non_total_Tm_arrow_a1abe2423176a2c28a9034cd681c0187))
; _: unit -> prop
(declare-fun Tm_arrow_1584e4c87a457f1777a95c06e090cc58 () Term)
; kinding_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_1584e4c87a457f1777a95c06e090cc58 (Tm_type U_zero))
  :named kinding_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(314,65-314,69); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(314,65-314,69); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.Typeclasses.fst(314,65-314,69); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))




; Encoding query formula : forall (st: FStar.Tactics.Typeclasses.st_t)
;   (g: FStar.Tactics.Typeclasses.tc_goal)
;   (k: (_: FStar.Tactics.Typeclasses.st_t -> FStar.Tactics.Effect.Tac Prims.unit))
;   (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: Prims.unit) (k: (_: Prims.unit -> Prims.prop)).
;             (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;             (forall (l: Prims.list FStar.Tactics.Typeclasses.glb_entry).
;                 (* - Could not prove post-condition *)
;                 forall (p: (_: Prims.unit -> Prims.prop)).
;                   (forall (r: Prims.unit). p r) ==>
;                   (forall (k: (_: Prims.unit -> Prims.prop)).
;                       (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                       ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let global’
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
       (HasType @x0 FStar.Tactics.Typeclasses.st_t)
       (HasType @x1 FStar.Tactics.Typeclasses.tc_goal)
       (HasType @x2 Non_total_Tm_arrow_a1abe2423176a2c28a9034cd681c0187)
       (HasType @x3 Prims.unit))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
          (forall ((@x5 Term))
           (! (implies
             (or label_1 (HasType @x5 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
             (forall ((@x6 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(315,4-315,9)
            (forall ((@x6 Term))
             (! (implies
               (HasType @x6 Prims.unit)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
                   (forall ((@x8 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(315,4-327,13)
                      (ApplyTT @x7 @x8))
                     :pattern ((ApplyTT @x7 @x8))
                     :qid @query.7)))
                  ;; def=FStar.Tactics.Typeclasses.fst(315,64-327,13); use=FStar.Tactics.Typeclasses.fst(315,64-327,13)
                  (forall ((@x8 Term))
                   (! (implies
                     (HasType @x8 (Prims.list U_zero FStar.Tactics.Typeclasses.glb_entry))
                     ;; def=FStar.Tactics.Typeclasses.fst(315,64-327,13); use=FStar.Tactics.Typeclasses.fst(315,64-327,13)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                         ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(319,6-325,17)
                         (forall ((@x10 Term))
                          (! (implies
                            (or label_2 (HasType @x10 Prims.unit))
                            ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(319,6-325,17)
                            (Valid
                             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(319,6-325,17)
                             (ApplyTT @x9 @x10)))
                           :pattern
                            (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(319,6-325,17)
                             (Valid
                              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(319,6-325,17)
                              (ApplyTT @x9 @x10)))
                           :qid @query.10)))
                        ;; def=FStar.Tactics.Typeclasses.fst(315,64-327,13); use=FStar.Tactics.Typeclasses.fst(315,64-327,13)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                            ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(319,6-325,17)
                            (forall ((@x11 Term))
                             (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(319,6-325,17)
                              (Valid
                               ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(319,6-325,17)
                               (ApplyTT @x10 @x11))
                              :pattern ((ApplyTT @x10 @x11))
                              :qid @query.12))
                            ;; def=FStar.Tactics.Typeclasses.fst(318,16-318,17); use=FStar.Tactics.Typeclasses.fst(319,12-319,13)
                            (not
                             ;; def=FStar.Tactics.Typeclasses.fst(318,16-318,17); use=FStar.Tactics.Typeclasses.fst(319,12-319,13)
                             (BoxBool_proj_0
                              (Prims.uu___is_Nil U_zero FStar.Tactics.Typeclasses.glb_entry @x8)))
                            ;; def=FStar.Tactics.Typeclasses.fst(318,16-318,17); use=FStar.Tactics.Typeclasses.fst(319,12-319,13)
                            (not
                             ;; def=FStar.Tactics.Typeclasses.fst(318,16-318,17); use=FStar.Tactics.Typeclasses.fst(319,12-319,13)
                             (BoxBool_proj_0
                              (Prims.uu___is_Cons U_zero FStar.Tactics.Typeclasses.glb_entry @x8))))
                           label_3)
                          :qid @query.11)))
                       :qid @query.9)))
                    :qid @query.8)))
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

; QUERY ID: (FStar.Tactics.Typeclasses.global, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun FStar.Pervasives.Native.tuple3 (Universe Universe Universe Term Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple3@tok (Universe Universe Universe) Term)
(declare-fun FStar.Stubs.Reflection.Types.typ () Term)
(declare-fun FStar.Stubs.Reflection.Types.universe () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.universes () Term)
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 146 (Term_constr_id (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple3))
  :named constructor_distinct_FStar.Pervasives.Native.tuple3))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 137 (Term_constr_id FStar.Stubs.Reflection.Types.universe))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.universe))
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
; Equation for FStar.Stubs.Reflection.Types.typ
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= FStar.Stubs.Reflection.Types.typ FStar.Stubs.Reflection.Types.term)
  :named equation_FStar.Stubs.Reflection.Types.typ))
; Equation for FStar.Stubs.Reflection.V2.Data.universes
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.universes
   (Prims.list U_zero FStar.Stubs.Reflection.Types.universe))
  :named equation_FStar.Stubs.Reflection.V2.Data.universes))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (= 147 (Term_constr_id (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2)))
    :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
    :qid fresh_token_FStar.Pervasives.Native.tuple3@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple3@tok))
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
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.typ (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.typ))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.universe))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.universes (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.universes))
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
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.typ (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.typ))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.universe))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.universes (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.universes))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_a1abe2423176a2c28a9034cd681c0187 () Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! (HasType Non_total_Tm_arrow_a1abe2423176a2c28a9034cd681c0187 (Tm_type U_unknown))
  :named non_total_function_typing_Non_total_Tm_arrow_a1abe2423176a2c28a9034cd681c0187))
; _: unit -> prop
(declare-fun Tm_arrow_1584e4c87a457f1777a95c06e090cc58 () Term)
; kinding_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_1584e4c87a457f1777a95c06e090cc58 (Tm_type U_zero))
  :named kinding_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(373,60-373,64); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(373,60-373,64); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.Typeclasses.fst(373,60-373,64); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))






; _: option sigelt -> prop
(declare-fun Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7 () Term)
; kinding_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7 (Tm_type U_zero))
  :named kinding_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(126,43-126,56); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))
; interpretation_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(126,43-126,56); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7)
     (and
      ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(126,43-126,56); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.sigelt))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7))

; _: option (list int) -> prop
(declare-fun Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c () Term)
; kinding_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c (Tm_type U_zero))
  :named kinding_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(222,19-222,36); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))
; interpretation_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(222,19-222,36); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c)
     (and
      ;; def=FStar.Tactics.Typeclasses.fst(222,19-222,36); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Pervasives.Native.option U_zero (Prims.list U_zero Prims.int)))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c))
; Encoding query formula : forall (st: FStar.Tactics.Typeclasses.st_t)
;   (k: (_: FStar.Tactics.Typeclasses.st_t -> FStar.Tactics.Effect.Tac Prims.unit))
;   (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: FStar.Stubs.Reflection.Types.typ) (k: (_: Prims.unit -> Prims.prop)).
;             (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;             (forall (r:
;                 FStar.Pervasives.Native.option (FStar.Stubs.Reflection.Types.fv &
;                     FStar.Stubs.Reflection.V2.Data.universes &
;                     Prims.list FStar.Stubs.Reflection.V2.Data.argv))
;                 (k: (_: Prims.unit -> Prims.prop)).
;                 (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                 (~(None? r) /\ ~(Some? r) ==> Prims.l_False) /\
;                 (forall (k: (_: Prims.unit -> Prims.prop)).
;                     (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                     ~(None? r) ==>
;                     (forall (x: FStar.Stubs.Reflection.Types.fv)
;                         (x: FStar.Stubs.Reflection.V2.Data.universes)
;                         (x: Prims.list FStar.Stubs.Reflection.V2.Data.argv)
;                         (k: (_: Prims.unit -> Prims.prop)).
;                         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                         r == FStar.Pervasives.Native.Some (x, x, x) ==>
;                         (forall (k: (_: Prims.unit -> Prims.prop)).
;                             (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                             (forall (k:
;                                 (
;                                       _:
;                                         FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.sigelt
; 
;                                     -> Prims.prop)).
;                                 (forall (r:
;                                     FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.sigelt
;                                     ).
;                                     {:pattern Prims.guard_free (k r)}
;                                     (forall (k: (_: Prims.unit -> Prims.prop)).
;                                         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)}
;                                             k r) ==>
;                                         (forall (k:
;                                             (
;                                                   _:
;                                                     FStar.Pervasives.Native.option (Prims.list Prims.int
;                                                         )
;                                                 -> Prims.prop)).
;                                             (forall (r:
;                                                 FStar.Pervasives.Native.option (Prims.list Prims.int
;                                                   )).
;                                                 {:pattern Prims.guard_free (k r)}
;                                                 k r) ==>
;                                             ~(None? r) /\ ~(Some? r) ==> Prims.l_False)) ==>
;                                     k r) ==>
;                                 (forall (r: FStar.Stubs.Reflection.Types.env).
;                                     k (FStar.Stubs.Reflection.V2.Builtins.lookup_typ r
;                                           (FStar.Stubs.Reflection.V2.Builtins.inspect_fv x))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let try_instances’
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
       (HasType @x0 FStar.Tactics.Typeclasses.st_t)
       (HasType @x1 Non_total_Tm_arrow_a1abe2423176a2c28a9034cd681c0187)
       (HasType @x2 Prims.unit))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
             (forall ((@x5 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(374,10-374,18)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 FStar.Stubs.Reflection.Types.typ)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                   (forall ((@x7 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                      (ApplyTT @x6 @x7))
                     :pattern ((ApplyTT @x6 @x7))
                     :qid @query.7)))
                  ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(375,8-375,11)
                  (forall ((@x7 Term))
                   (! (implies
                     (HasType
                      @x7
                      (FStar.Pervasives.Native.option
                       U_zero
                       (FStar.Pervasives.Native.tuple3
                        U_zero
                        U_zero
                        U_zero
                        FStar.Stubs.Reflection.Types.fv
                        FStar.Stubs.Reflection.V2.Data.universes
                        (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))))
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType @x8 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                         ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                         (forall ((@x9 Term))
                          (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                           (Valid
                            ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                            (ApplyTT @x8 @x9))
                           :pattern ((ApplyTT @x8 @x9))
                           :qid @query.10)))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                        (and
                         (implies
                          ;; def=FStar.Tactics.Typeclasses.fst(375,8-375,13); use=FStar.Tactics.Typeclasses.fst(375,8-375,13)
                          (and
                           ;; def=FStar.Tactics.Typeclasses.fst(375,8-375,13); use=FStar.Tactics.Typeclasses.fst(375,8-375,13)
                           (not
                            ;; def=FStar.Tactics.Typeclasses.fst(375,8-375,13); use=FStar.Tactics.Typeclasses.fst(375,8-375,13)
                            (BoxBool_proj_0
                             (FStar.Pervasives.Native.uu___is_None
                              U_zero
                              (FStar.Pervasives.Native.tuple3
                               U_zero
                               U_zero
                               U_zero
                               FStar.Stubs.Reflection.Types.fv
                               FStar.Stubs.Reflection.V2.Data.universes
                               (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))
                              @x7)))
                           ;; def=FStar.Tactics.Typeclasses.fst(375,8-375,13); use=FStar.Tactics.Typeclasses.fst(375,8-375,13)
                           (not
                            ;; def=FStar.Tactics.Typeclasses.fst(375,8-375,13); use=FStar.Tactics.Typeclasses.fst(375,8-375,13)
                            (BoxBool_proj_0
                             (FStar.Pervasives.Native.uu___is_Some
                              U_zero
                              (FStar.Pervasives.Native.tuple3
                               U_zero
                               U_zero
                               U_zero
                               FStar.Stubs.Reflection.Types.fv
                               FStar.Stubs.Reflection.V2.Data.universes
                               (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))
                              @x7))))
                          label_2)
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                             (forall ((@x10 Term))
                              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                               (Valid
                                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                (ApplyTT @x9 @x10))
                               :pattern ((ApplyTT @x9 @x10))
                               :qid @query.12))
                             ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                             (not
                              ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                              (BoxBool_proj_0
                               (FStar.Pervasives.Native.uu___is_None
                                U_zero
                                (FStar.Pervasives.Native.tuple3
                                 U_zero
                                 U_zero
                                 U_zero
                                 FStar.Stubs.Reflection.Types.fv
                                 FStar.Stubs.Reflection.V2.Data.universes
                                 (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))
                                @x7))))
                            ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                            (forall ((@x10 Term))
                             (! (implies
                               (HasType @x10 FStar.Stubs.Reflection.Types.fv)
                               ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                               (forall ((@x11 Term))
                                (! (implies
                                  (HasType @x11 FStar.Stubs.Reflection.V2.Data.universes)
                                  ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                  (forall ((@x12 Term))
                                   (! (implies
                                     (HasType
                                      @x12
                                      (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType @x13 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                         ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                         (forall ((@x14 Term))
                                          (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                           (Valid
                                            ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                            (ApplyTT @x13 @x14))
                                           :pattern ((ApplyTT @x13 @x14))
                                           :qid @query.17))
                                         ;; def=FStar.Tactics.Typeclasses.fst(375,8-380,28); use=FStar.Tactics.Typeclasses.fst(375,8-380,28)
                                         (=
                                          @x7
                                          (FStar.Pervasives.Native.Some
                                           U_zero
                                           (FStar.Pervasives.Native.tuple3
                                            U_zero
                                            U_zero
                                            U_zero
                                            FStar.Stubs.Reflection.Types.fv
                                            FStar.Stubs.Reflection.V2.Data.universes
                                            (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))
                                           (FStar.Pervasives.Native.Mktuple3
                                            U_zero
                                            U_zero
                                            U_zero
                                            FStar.Stubs.Reflection.Types.fv
                                            FStar.Stubs.Reflection.V2.Data.universes
                                            (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv)
                                            @x10
                                            @x11
                                            @x12))))
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (and
                                            (HasType @x14 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                            ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                            (forall ((@x15 Term))
                                             (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                              (Valid
                                               ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                               (ApplyTT @x14 @x15))
                                              :pattern ((ApplyTT @x14 @x15))
                                              :qid @query.19)))
                                           ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x15
                                                Tm_arrow_1b8fb9c330967eb4b372035d17e5a0e7)
                                               ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                               (forall ((@x16 Term))
                                                (! (implies
                                                  (forall ((@x17 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x17
                                                       Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                                      ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                                      (forall ((@x18 Term))
                                                       (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                                        (Valid
                                                         ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                                         (ApplyTT @x17 @x18))
                                                        :pattern ((ApplyTT @x17 @x18))
                                                        :qid @query.23)))
                                                     (forall ((@x18 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType
                                                          @x18
                                                          Tm_arrow_b75a033dea41f8bca8b6cb3512fe754c)
                                                         ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                                         (forall ((@x19 Term))
                                                          (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                                           (Valid
                                                            ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                                            (ApplyTT @x18 @x19))
                                                           :pattern ((ApplyTT @x18 @x19))
                                                           :qid @query.25))
                                                         ;; def=FStar.Tactics.Typeclasses.fst(382,8-382,12); use=FStar.Tactics.Typeclasses.fst(383,24-383,28)
                                                         (not
                                                          ;; def=FStar.Tactics.Typeclasses.fst(382,8-382,12); use=FStar.Tactics.Typeclasses.fst(383,24-383,28)
                                                          (BoxBool_proj_0
                                                           (FStar.Pervasives.Native.uu___is_None
                                                            U_zero
                                                            FStar.Stubs.Reflection.Types.sigelt
                                                            @x16)))
                                                         ;; def=FStar.Tactics.Typeclasses.fst(382,8-382,12); use=FStar.Tactics.Typeclasses.fst(383,24-383,28)
                                                         (not
                                                          ;; def=FStar.Tactics.Typeclasses.fst(382,8-382,12); use=FStar.Tactics.Typeclasses.fst(383,24-383,28)
                                                          (BoxBool_proj_0
                                                           (FStar.Pervasives.Native.uu___is_Some
                                                            U_zero
                                                            FStar.Stubs.Reflection.Types.sigelt
                                                            @x16))))
                                                        label_3)
                                                       :qid @query.24)))
                                                    :qid @query.22))
                                                  ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                                  (Valid
                                                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                                   (ApplyTT @x15 @x16)))
                                                 :weight 0
                                                 :pattern ((ApplyTT @x15 @x16))
                                                 :qid @query.21)))
                                              ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(382,27-382,34)
                                              (forall ((@x16 Term))
                                               (! (implies
                                                 (HasType @x16 FStar.Stubs.Reflection.Types.env)
                                                 ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                                 (Valid
                                                  ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.Typeclasses.fst(373,66-394,5)
                                                  (ApplyTT
                                                   @x15
                                                   (FStar.Stubs.Reflection.V2.Builtins.lookup_typ
                                                    @x16
                                                    (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                                                     @x10)))))
                                                :qid @query.26)))
                                             :qid @query.20)))
                                          :qid @query.18)))
                                       :qid @query.16)))
                                    :qid @query.15)))
                                 :qid @query.14)))
                              :qid @query.13)))
                           :qid @query.11))))
                       :qid @query.9)))
                    :qid @query.8)))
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

; QUERY ID: (FStar.Tactics.Typeclasses.try_instances, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Sealed.Inhabited.is_sealed (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.seal (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed (Universe Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed_ (Universe Term Term) Term)
(declare-fun FStar.Sealed.seal (Universe Term Term) Term)
(declare-fun FStar.Sealed.sealed (Universe Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.ppname_t () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Mkbinder (Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkbinder_@attrs (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkbinder_@ppname (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkbinder_@qual (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkbinder_@sort (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkbinder_@uniq (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.binder () Term)
(declare-fun Prims.nat () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_7e75d739e79b03c778243bc861740e44 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Mkbinder ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 107)
  (=
   __@x0
   (FStar.Tactics.NamedView.Mkbinder
    (FStar.Tactics.NamedView.Mkbinder_@uniq __@x0)
    (FStar.Tactics.NamedView.Mkbinder_@ppname __@x0)
    (FStar.Tactics.NamedView.Mkbinder_@sort __@x0)
    (FStar.Tactics.NamedView.Mkbinder_@qual __@x0)
    (FStar.Tactics.NamedView.Mkbinder_@attrs __@x0)))))
; Constructor distinct
;;; Fact-ids: Name FStar.Sealed.sealed; Namespace FStar.Sealed
(assert
 (! ;; def=FStar.Sealed.fsti(34,9-34,15); use=FStar.Sealed.fsti(34,9-34,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Sealed.sealed @u0 @x1)))
    :pattern ((FStar.Sealed.sealed @u0 @x1))
    :qid constructor_distinct_FStar.Sealed.sealed))
  :named constructor_distinct_FStar.Sealed.sealed))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 107 (Term_constr_id (FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Tactics.NamedView.Mkbinder))
  :named constructor_distinct_FStar.Tactics.NamedView.Mkbinder))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! (= 101 (Term_constr_id FStar.Tactics.NamedView.binder))
  :named constructor_distinct_FStar.Tactics.NamedView.binder))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.NamedView.binder)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.ppname_t)
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x4 FStar.Stubs.Reflection.V2.Data.aqualv)
      (HasTypeFuel @u0 @x5 (Prims.list U_zero FStar.Tactics.NamedView.term))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.NamedView.binder))
    :qid data_elim_FStar.Tactics.NamedView.Mkbinder))
  :named data_elim_FStar.Tactics.NamedView.Mkbinder))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.ppname_t)
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x4 FStar.Stubs.Reflection.V2.Data.aqualv)
      (HasTypeFuel @u0 @x5 (Prims.list U_zero FStar.Tactics.NamedView.term)))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.NamedView.binder))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.NamedView.binder))
    :qid data_typing_intro_FStar.Tactics.NamedView.Mkbinder@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Mkbinder@tok))
; Equation for FStar.Sealed.Inhabited.is_sealed
;;; Fact-ids: Name FStar.Sealed.Inhabited.is_sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(36,4-36,13); use=FStar.Sealed.Inhabited.fst(36,4-36,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3) Prims.l_True)
    :pattern ((FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3))
    :qid equation_FStar.Sealed.Inhabited.is_sealed))
  :named equation_FStar.Sealed.Inhabited.is_sealed))
; Equation for FStar.Sealed.Inhabited.seal
;;; Fact-ids: Name FStar.Sealed.Inhabited.seal; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(48,4-48,8); use=FStar.Sealed.Inhabited.fst(48,4-48,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x3) (FStar.Sealed.seal @u0 @x1 @x3))
    :pattern ((FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x3))
    :qid equation_FStar.Sealed.Inhabited.seal))
  :named equation_FStar.Sealed.Inhabited.seal))
; Equation for FStar.Sealed.Inhabited.sealed
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(42,4-42,10); use=FStar.Sealed.Inhabited.fst(42,4-42,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Sealed.Inhabited.sealed @u0 @x1 @x2)
     (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2))
    :pattern ((FStar.Sealed.Inhabited.sealed @u0 @x1 @x2))
    :qid equation_FStar.Sealed.Inhabited.sealed))
  :named equation_FStar.Sealed.Inhabited.sealed))
; Equation for FStar.Sealed.Inhabited.sealed_
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed_; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(30,4-30,11); use=FStar.Sealed.Inhabited.fst(30,4-30,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2) (FStar.Sealed.sealed @u0 @x1))
    :pattern ((FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2))
    :qid equation_FStar.Sealed.Inhabited.sealed_))
  :named equation_FStar.Sealed.Inhabited.sealed_))
; Equation for FStar.Stubs.Reflection.V2.Data.ppname_t
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ppname_t; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.ppname_t
   (FStar.Sealed.Inhabited.sealed U_zero Prims.string (BoxString (FString_const 0))))
  :named equation_FStar.Stubs.Reflection.V2.Data.ppname_t))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.binder)
     (is-FStar.Tactics.NamedView.Mkbinder @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.binder))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.binder))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.binder))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ppname_t; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.ppname_t (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.ppname_t))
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
; haseq for Tm_refine_7e75d739e79b03c778243bc861740e44
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(45,4-45,37); use=FStar.Sealed.Inhabited.fst(45,4-45,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2))))
    :qid haseqTm_refine_7e75d739e79b03c778243bc861740e44))
  :named haseqTm_refine_7e75d739e79b03c778243bc861740e44))
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.binder (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.binder@tok))
; Lemma: FStar.Sealed.Inhabited.sealed_singleton
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed_singleton; Namespace FStar.Sealed.Inhabited
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.Sealed.Inhabited.sealed @u0 @x1 @x2)))
     ;; def=FStar.Sealed.Inhabited.fst(55,10-55,29); use=FStar.Sealed.Inhabited.fst(55,10-55,29)
     (= @x3 (FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x2)))
    :pattern ((FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Sealed.Inhabited.sealed_singleton))
  :named lemma_FStar.Sealed.Inhabited.sealed_singleton))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkbinder_@attrs (FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkbinder_@attrs))
  :named projection_inverse_FStar.Tactics.NamedView.Mkbinder_@attrs))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkbinder_@ppname
      (FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
     @x1)
    :pattern ((FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkbinder_@ppname))
  :named projection_inverse_FStar.Tactics.NamedView.Mkbinder_@ppname))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkbinder_@qual (FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
     @x3)
    :pattern ((FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkbinder_@qual))
  :named projection_inverse_FStar.Tactics.NamedView.Mkbinder_@qual))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkbinder_@sort (FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
     @x2)
    :pattern ((FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkbinder_@sort))
  :named projection_inverse_FStar.Tactics.NamedView.Mkbinder_@sort))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkbinder_@uniq (FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
     @x0)
    :pattern ((FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkbinder_@uniq))
  :named projection_inverse_FStar.Tactics.NamedView.Mkbinder_@uniq))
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
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(45,4-45,37); use=FStar.Sealed.Inhabited.fst(45,4-45,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7e75d739e79b03c778243bc861740e44 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Sealed.Inhabited.sealed_ @u2 @x3 @x4))
      ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Sealed.Inhabited.fst(45,24-45,35)
      (Valid
       ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Sealed.Inhabited.fst(45,24-45,35)
       (FStar.Sealed.Inhabited.is_sealed @u2 @x3 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7e75d739e79b03c778243bc861740e44 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7e75d739e79b03c778243bc861740e44))
  :named refinement_interpretation_Tm_refine_7e75d739e79b03c778243bc861740e44))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(45,4-45,37); use=FStar.Sealed.Inhabited.fst(45,4-45,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7e75d739e79b03c778243bc861740e44))
  :named refinement_kinding_Tm_refine_7e75d739e79b03c778243bc861740e44))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.NamedView.binder)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.NamedView.binder))
    :qid subterm_ordering_FStar.Tactics.NamedView.Mkbinder))
  :named subterm_ordering_FStar.Tactics.NamedView.Mkbinder))
; free var typing
;;; Fact-ids: Name FStar.Sealed.Inhabited.is_sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(36,4-36,13); use=FStar.Sealed.Inhabited.fst(36,4-36,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2)))
     (HasType (FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sealed.Inhabited.is_sealed))
  :named typing_FStar.Sealed.Inhabited.is_sealed))
; free var typing
;;; Fact-ids: Name FStar.Sealed.Inhabited.seal; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(48,4-48,8); use=FStar.Sealed.Inhabited.fst(48,4-48,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 @x1))
     (HasType
      (FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x3)
      (FStar.Sealed.Inhabited.sealed @u0 @x1 @x2)))
    :pattern ((FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sealed.Inhabited.seal))
  :named typing_FStar.Sealed.Inhabited.seal))
; free var typing
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(42,4-42,10); use=FStar.Sealed.Inhabited.fst(42,4-42,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Sealed.Inhabited.sealed @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((FStar.Sealed.Inhabited.sealed @u0 @x1 @x2))
    :qid typing_FStar.Sealed.Inhabited.sealed))
  :named typing_FStar.Sealed.Inhabited.sealed))
; free var typing
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed_; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(30,4-30,11); use=FStar.Sealed.Inhabited.fst(30,4-30,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2))
    :qid typing_FStar.Sealed.Inhabited.sealed_))
  :named typing_FStar.Sealed.Inhabited.sealed_))
; free var typing
;;; Fact-ids: Name FStar.Sealed.seal; Namespace FStar.Sealed
(assert
 (! ;; def=FStar.Sealed.fsti(47,4-47,8); use=FStar.Sealed.fsti(47,4-47,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Sealed.seal @u0 @x1 @x2) (FStar.Sealed.sealed @u0 @x1)))
    :pattern ((FStar.Sealed.seal @u0 @x1 @x2))
    :qid typing_FStar.Sealed.seal))
  :named typing_FStar.Sealed.seal))
; free var typing
;;; Fact-ids: Name FStar.Sealed.sealed; Namespace FStar.Sealed
(assert
 (! ;; def=FStar.Sealed.fsti(34,9-34,15); use=FStar.Sealed.fsti(34,9-34,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Sealed.sealed @u0 @x1) (Tm_type U_zero)))
    :pattern ((FStar.Sealed.sealed @u0 @x1))
    :qid typing_FStar.Sealed.sealed))
  :named typing_FStar.Sealed.sealed))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ppname_t; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.ppname_t (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.ppname_t))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
(push) ;; push{1
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Typeclasses.mk_abs (Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Typeclasses.mk_abs@tok () Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: term -> prop
(declare-fun Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6 () Term)
; kinding_Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6 (Tm_type U_zero))
  :named kinding_Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(477,54-477,58); use=FStar.Tactics.Typeclasses.fst(478,4-480,47)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6))
    :qid FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6))
  :named FStar.Tactics.Typeclasses_pre_typing_Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6))
; interpretation_Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Typeclasses.fst(477,54-477,58); use=FStar.Tactics.Typeclasses.fst(478,4-480,47)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6)
     (and
      ;; def=FStar.Tactics.Typeclasses.fst(477,54-477,58); use=FStar.Tactics.Typeclasses.fst(478,4-480,47)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 FStar.Tactics.NamedView.term) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6))
    :qid FStar.Tactics.Typeclasses_interpretation_Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6))
  :named FStar.Tactics.Typeclasses_interpretation_Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6))

; Encoding query formula : forall (bs: Prims.list FStar.Tactics.NamedView.binder) (body: FStar.Tactics.NamedView.term).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Tactics.NamedView.term -> Prims.prop)).
;     (forall (r: FStar.Tactics.NamedView.term). p r) ==>
;     (forall (k: (_: FStar.Tactics.NamedView.term -> Prims.prop)).
;         (forall (r: FStar.Tactics.NamedView.term). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? bs) /\ ~(Cons? bs) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec mk_abs’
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
       (HasType @x0 (Prims.list U_zero FStar.Tactics.NamedView.binder))
       (HasType @x1 FStar.Tactics.NamedView.term))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(478,4-480,47)
          (forall ((@x3 Term))
           (! (implies
             (or label_1 (HasType @x3 FStar.Tactics.NamedView.term))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(478,4-480,47)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(478,4-480,47)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(478,4-480,47)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(478,4-480,47)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Tm_arrow_05dff37a78286b9a4ac7a8f2ed56cbb6)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(478,4-480,47)
             (forall ((@x4 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(478,4-480,47)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(478,4-480,47)
                (ApplyTT @x3 @x4))
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.4))
             ;; def=FStar.Tactics.Typeclasses.fst(477,16-477,18); use=FStar.Tactics.Typeclasses.fst(478,10-478,12)
             (not
              ;; def=FStar.Tactics.Typeclasses.fst(477,16-477,18); use=FStar.Tactics.Typeclasses.fst(478,10-478,12)
              (BoxBool_proj_0 (Prims.uu___is_Nil U_zero FStar.Tactics.NamedView.binder @x0)))
             ;; def=FStar.Tactics.Typeclasses.fst(477,16-477,18); use=FStar.Tactics.Typeclasses.fst(478,10-478,12)
             (not
              ;; def=FStar.Tactics.Typeclasses.fst(477,16-477,18); use=FStar.Tactics.Typeclasses.fst(478,10-478,12)
              (BoxBool_proj_0 (Prims.uu___is_Cons U_zero FStar.Tactics.NamedView.binder @x0))))
            label_2)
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

; QUERY ID: (FStar.Tactics.Typeclasses.mk_abs, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.__proj__Cons__item__tl (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
; haseq for Tm_refine_f360832bc8ab26c0c0b0547e2b675640
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1))))
    :qid haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.Cons_@tl @x2))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@tl))
  :named proj_equation_Prims.Cons_@tl))
; refinement_interpretation
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
; refinement kinding
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
; free var typing
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid typing_Prims.__proj__Cons__item__tl))
  :named typing_Prims.__proj__Cons__item__tl))
(push) ;; push{1
; universe local constant
(declare-fun uu___206 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Typeclasses.last (Universe Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Typeclasses.last@tok (Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall ('a: Type) (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: 'a -> Prims.prop)).
;     (forall (r: 'a). p r) ==>
;     (forall (k: (_: 'a -> Prims.prop)).
;         (forall (r: 'a). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? l) /\ ~(Cons? l && Nil? l.tl) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec last’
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
      (and (HasType @x0 (Tm_type uu___206)) (HasType @x1 (Prims.list uu___206 @x0)))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___206))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Typeclasses.fst(484,2-487,20)
          (forall ((@x3 Term))
           (! (implies
             (or label_1 (HasType @x3 @x0))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(484,2-487,20)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(484,2-487,20)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(484,2-487,20)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Typeclasses.fst(484,2-487,20)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___206))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Typeclasses.fst(484,2-487,20)
             (forall ((@x4 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(484,2-487,20)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Typeclasses.fst(484,2-487,20)
                (ApplyTT @x3 @x4))
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.4))
             ;; def=FStar.Tactics.Typeclasses.fst(483,14-483,15); use=FStar.Tactics.Typeclasses.fst(484,8-484,9)
             (not
              ;; def=FStar.Tactics.Typeclasses.fst(483,14-483,15); use=FStar.Tactics.Typeclasses.fst(484,8-484,9)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___206 @x0 @x1)))
             ;; def=FStar.Tactics.Typeclasses.fst(484,2-487,20); use=FStar.Tactics.Typeclasses.fst(484,2-487,20)
             (not
              ;; def=FStar.Tactics.Typeclasses.fst(484,2-487,20); use=FStar.Tactics.Typeclasses.fst(484,2-487,20)
              (and
               (BoxBool_proj_0 (Prims.uu___is_Cons uu___206 @x0 @x1))
               (BoxBool_proj_0
                (Prims.uu___is_Nil uu___206 @x0 (Prims.__proj__Cons__item__tl uu___206 @x0 @x1)))))
             ;; def=FStar.Tactics.Typeclasses.fst(483,14-483,15); use=FStar.Tactics.Typeclasses.fst(484,8-484,9)
             (not
              ;; def=FStar.Tactics.Typeclasses.fst(483,14-483,15); use=FStar.Tactics.Typeclasses.fst(484,8-484,9)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___206 @x0 @x1))))
            label_2)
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

; QUERY ID: (FStar.Tactics.Typeclasses.last, 1)
; STATUS: unsat
