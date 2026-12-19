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
(declare-fun Prims.__proj__Cons__item__tl (Universe Term Term) Term)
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
(declare-fun Prims.string () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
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
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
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
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.Cons_@tl @x2))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@tl))
  :named proj_equation_Prims.Cons_@tl))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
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
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___363 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Print.print_list_aux (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Print.print_list_aux@tok (Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Print.fst(21,26-21,42); use=FStar.Tactics.Print.fst(21,26-21,42)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Print.fst(21,26-21,42); use=FStar.Tactics.Print.fst(21,26-21,42)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310))
  :named non_total_function_typing_Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310))
; _: string -> prop
(declare-fun Tm_arrow_782bb211180e831b6cc986b2ccb0cf60 () Term)
; kinding_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_782bb211180e831b6cc986b2ccb0cf60 (Tm_type U_zero))
  :named kinding_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Print.fst(21,63-21,69); use=FStar.Tactics.Print.fst(22,2-25,45)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
    :qid FStar.Tactics.Print_pre_typing_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
  :named FStar.Tactics.Print_pre_typing_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
; interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Print.fst(21,63-21,69); use=FStar.Tactics.Print.fst(22,2-25,45)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
     (and
      ;; def=FStar.Tactics.Print.fst(21,63-21,69); use=FStar.Tactics.Print.fst(22,2-25,45)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.string) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Print_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
    :qid FStar.Tactics.Print_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
  :named FStar.Tactics.Print_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))

; Encoding query formula : forall ('a: Type) (f: (_: 'a -> FStar.Tactics.Effect.Tac Prims.string)) (xs: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.string -> Prims.prop)).
;     (forall (r: Prims.string). p r) ==>
;     (forall (k: (_: Prims.string -> Prims.prop)).
;         (forall (r: Prims.string). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? xs) /\ ~(Cons? xs && Nil? xs.tl) /\ ~(Cons? xs) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec print_list_aux’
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
       (HasType @x0 (Tm_type uu___363))
       (HasType @x1 (Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 @x0))
       (HasType @x2 (Prims.list uu___363 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Print.fst(22,2-25,45)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 Prims.string))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Print.fst(22,2-25,45)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Print.fst(22,2-25,45)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Print.fst(22,2-25,45)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Print.fst(22,2-25,45)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Print.fst(22,2-25,45)
             (forall ((@x5 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Print.fst(22,2-25,45)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Print.fst(22,2-25,45)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.Tactics.Print.fst(21,45-21,47); use=FStar.Tactics.Print.fst(22,8-22,10)
             (not
              ;; def=FStar.Tactics.Print.fst(21,45-21,47); use=FStar.Tactics.Print.fst(22,8-22,10)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___363 @x0 @x2)))
             ;; def=FStar.Tactics.Print.fst(22,2-25,45); use=FStar.Tactics.Print.fst(22,2-25,45)
             (not
              ;; def=FStar.Tactics.Print.fst(22,2-25,45); use=FStar.Tactics.Print.fst(22,2-25,45)
              (and
               (BoxBool_proj_0 (Prims.uu___is_Cons uu___363 @x0 @x2))
               (BoxBool_proj_0
                (Prims.uu___is_Nil uu___363 @x0 (Prims.__proj__Cons__item__tl uu___363 @x0 @x2)))))
             ;; def=FStar.Tactics.Print.fst(21,45-21,47); use=FStar.Tactics.Print.fst(22,8-22,10)
             (not
              ;; def=FStar.Tactics.Print.fst(21,45-21,47); use=FStar.Tactics.Print.fst(22,8-22,10)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___363 @x0 @x2))))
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

; QUERY ID: (FStar.Tactics.Print.print_list_aux, 1)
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
(declare-fun FStar.Stubs.Reflection.Types.universe () Term)
(declare-fun FStar.Stubs.Reflection.Types.universe_uvar () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.universes () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_BVar (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Uv_BVar_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_Max (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Uv_Max_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_Name (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Uv_Name_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_Succ (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Uv_Succ_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_Unif (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Uv_Unif_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_Unk () Term)
; data constructor proxy: FStar.Tactics.NamedView.Uv_Unk
(declare-fun FStar.Tactics.NamedView.Uv_Unk@tok () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_Zero () Term)
; data constructor proxy: FStar.Tactics.NamedView.Uv_Zero
(declare-fun FStar.Tactics.NamedView.Uv_Zero@tok () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.named_universe_view () Term)
(declare-fun FStar.Tactics.NamedView.univ_name () Term)
(declare-fun FStar.Tactics.NamedView.universe () Term)
(declare-fun FStar.Tactics.NamedView.uu___is_Uv_BVar (Term) Term)
(declare-fun FStar.Tactics.NamedView.uu___is_Uv_Max (Term) Term)
(declare-fun FStar.Tactics.NamedView.uu___is_Uv_Name (Term) Term)
(declare-fun FStar.Tactics.NamedView.uu___is_Uv_Succ (Term) Term)
(declare-fun FStar.Tactics.NamedView.uu___is_Uv_Unif (Term) Term)
(declare-fun FStar.Tactics.NamedView.uu___is_Uv_Unk (Term) Term)
(declare-fun FStar.Tactics.NamedView.uu___is_Uv_Zero (Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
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
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_BVar ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 142)
  (= __@x0 (FStar.Tactics.NamedView.Uv_BVar (FStar.Tactics.NamedView.Uv_BVar_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_Max ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 137)
  (= __@x0 (FStar.Tactics.NamedView.Uv_Max (FStar.Tactics.NamedView.Uv_Max_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_Name ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 147)
  (= __@x0 (FStar.Tactics.NamedView.Uv_Name (FStar.Tactics.NamedView.Uv_Name_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_Succ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 132)
  (= __@x0 (FStar.Tactics.NamedView.Uv_Succ (FStar.Tactics.NamedView.Uv_Succ_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_Unif ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 152)
  (= __@x0 (FStar.Tactics.NamedView.Uv_Unif (FStar.Tactics.NamedView.Uv_Unif_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_Unk ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 157) (= __@x0 FStar.Tactics.NamedView.Uv_Unk)))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_Zero ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 130) (= __@x0 FStar.Tactics.NamedView.Uv_Zero)))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 137 (Term_constr_id FStar.Stubs.Reflection.Types.universe))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.universe))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe_uvar; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 134 (Term_constr_id FStar.Stubs.Reflection.Types.universe_uvar))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.universe_uvar))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@x0 Term))
   (! (= 142 (Term_constr_id (FStar.Tactics.NamedView.Uv_BVar @x0)))
    :pattern ((FStar.Tactics.NamedView.Uv_BVar @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Uv_BVar))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_BVar))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@x0 Term))
   (! (= 137 (Term_constr_id (FStar.Tactics.NamedView.Uv_Max @x0)))
    :pattern ((FStar.Tactics.NamedView.Uv_Max @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Uv_Max))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_Max))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@x0 Term))
   (! (= 147 (Term_constr_id (FStar.Tactics.NamedView.Uv_Name @x0)))
    :pattern ((FStar.Tactics.NamedView.Uv_Name @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Uv_Name))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_Name))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@x0 Term))
   (! (= 132 (Term_constr_id (FStar.Tactics.NamedView.Uv_Succ @x0)))
    :pattern ((FStar.Tactics.NamedView.Uv_Succ @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Uv_Succ))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_Succ))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@x0 Term))
   (! (= 152 (Term_constr_id (FStar.Tactics.NamedView.Uv_Unif @x0)))
    :pattern ((FStar.Tactics.NamedView.Uv_Unif @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Uv_Unif))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_Unif))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= 157 (Term_constr_id FStar.Tactics.NamedView.Uv_Unk))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_Unk))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= 130 (Term_constr_id FStar.Tactics.NamedView.Uv_Zero))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_Zero))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= 124 (Term_constr_id FStar.Tactics.NamedView.named_universe_view))
  :named constructor_distinct_FStar.Tactics.NamedView.named_universe_view))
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
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_BVar @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (HasTypeFuel @u0 @x1 Prims.nat))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_BVar @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_elim_FStar.Tactics.NamedView.Uv_BVar))
  :named data_elim_FStar.Tactics.NamedView.Uv_BVar))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Max @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.universes))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Max @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_elim_FStar.Tactics.NamedView.Uv_Max))
  :named data_elim_FStar.Tactics.NamedView.Uv_Max))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Name @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.univ_name))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Name @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_elim_FStar.Tactics.NamedView.Uv_Name))
  :named data_elim_FStar.Tactics.NamedView.Uv_Name))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Succ @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.universe))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Succ @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_elim_FStar.Tactics.NamedView.Uv_Succ))
  :named data_elim_FStar.Tactics.NamedView.Uv_Succ))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Unif @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.universe_uvar))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Unif @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_elim_FStar.Tactics.NamedView.Uv_Unif))
  :named data_elim_FStar.Tactics.NamedView.Uv_Unif))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.nat)
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Uv_BVar @x1)
      FStar.Tactics.NamedView.named_universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Uv_BVar @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_BVar@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_BVar@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.universes)
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Uv_Max @x1)
      FStar.Tactics.NamedView.named_universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Uv_Max @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_Max@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_Max@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.univ_name)
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Uv_Name @x1)
      FStar.Tactics.NamedView.named_universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Uv_Name @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_Name@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_Name@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.universe)
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Uv_Succ @x1)
      FStar.Tactics.NamedView.named_universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Uv_Succ @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_Succ@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_Succ@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.universe_uvar)
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Uv_Unif @x1)
      FStar.Tactics.NamedView.named_universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Uv_Unif @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_Unif@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_Unif@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(62,4-62,10); use=FStar.Tactics.NamedView.fsti(62,4-62,10)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Tactics.NamedView.Uv_Unk FStar.Tactics.NamedView.named_universe_view)
    :pattern
     ((HasTypeFuel @u0 FStar.Tactics.NamedView.Uv_Unk FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_Unk@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_Unk@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(56,4-56,11); use=FStar.Tactics.NamedView.fsti(56,4-56,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Tactics.NamedView.Uv_Zero FStar.Tactics.NamedView.named_universe_view)
    :pattern
     ((HasTypeFuel @u0 FStar.Tactics.NamedView.Uv_Zero FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_Zero@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_Zero@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_BVar; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Uv_BVar @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Uv_BVar @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_BVar @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Uv_BVar))
  :named disc_equation_FStar.Tactics.NamedView.Uv_BVar))
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Max; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Uv_Max @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Uv_Max @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Max @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Uv_Max))
  :named disc_equation_FStar.Tactics.NamedView.Uv_Max))
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Name; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Uv_Name @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Uv_Name @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Name @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Uv_Name))
  :named disc_equation_FStar.Tactics.NamedView.Uv_Name))
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Succ; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Uv_Succ @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Uv_Succ @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Succ @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Uv_Succ))
  :named disc_equation_FStar.Tactics.NamedView.Uv_Succ))
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Unif; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Uv_Unif @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Uv_Unif @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Unif @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Uv_Unif))
  :named disc_equation_FStar.Tactics.NamedView.Uv_Unif))
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(62,4-62,10); use=FStar.Tactics.NamedView.fsti(62,4-62,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Uv_Unk @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Uv_Unk @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Unk @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Uv_Unk))
  :named disc_equation_FStar.Tactics.NamedView.Uv_Unk))
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Zero; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(56,4-56,11); use=FStar.Tactics.NamedView.fsti(56,4-56,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Uv_Zero @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Uv_Zero @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Zero @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Uv_Zero))
  :named disc_equation_FStar.Tactics.NamedView.Uv_Zero))
; equality for proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.Uv_Unk@tok FStar.Tactics.NamedView.Uv_Unk)
  :named equality_tok_FStar.Tactics.NamedView.Uv_Unk@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.Uv_Zero@tok FStar.Tactics.NamedView.Uv_Zero)
  :named equality_tok_FStar.Tactics.NamedView.Uv_Zero@tok))
; Equation for FStar.Stubs.Reflection.V2.Data.universes
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.universes
   (Prims.list U_zero FStar.Stubs.Reflection.Types.universe))
  :named equation_FStar.Stubs.Reflection.V2.Data.universes))
; Equation for FStar.Tactics.NamedView.univ_name
;;; Fact-ids: Name FStar.Tactics.NamedView.univ_name; Namespace FStar.Tactics.NamedView
(assert
 (! (=
   FStar.Tactics.NamedView.univ_name
   (FStar.Pervasives.Native.tuple2 U_zero U_zero Prims.string (FStar.Range.range Dummy_value)))
  :named equation_FStar.Tactics.NamedView.univ_name))
; Equation for FStar.Tactics.NamedView.universe
;;; Fact-ids: Name FStar.Tactics.NamedView.universe; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.universe FStar.Stubs.Reflection.Types.universe)
  :named equation_FStar.Tactics.NamedView.universe))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(55,5-55,24); use=FStar.Tactics.NamedView.fsti(55,5-55,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.NamedView.named_universe_view)
     (or
      (is-FStar.Tactics.NamedView.Uv_Zero @x1)
      (is-FStar.Tactics.NamedView.Uv_Succ @x1)
      (is-FStar.Tactics.NamedView.Uv_Max @x1)
      (is-FStar.Tactics.NamedView.Uv_BVar @x1)
      (is-FStar.Tactics.NamedView.Uv_Name @x1)
      (is-FStar.Tactics.NamedView.Uv_Unif @x1)
      (is-FStar.Tactics.NamedView.Uv_Unk @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.NamedView.named_universe_view))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.named_universe_view))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.named_universe_view))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.universe))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe_uvar; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe_uvar (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.universe_uvar))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.universes (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.universes))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.univ_name; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.univ_name (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.univ_name))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.universe; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.universe (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.universe))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.named_universe_view (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.named_universe_view@tok))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Uv_BVar_@_0 (FStar.Tactics.NamedView.Uv_BVar @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Uv_BVar @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Uv_BVar_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Uv_BVar_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Uv_Max_@_0 (FStar.Tactics.NamedView.Uv_Max @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Uv_Max @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Uv_Max_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Uv_Max_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Uv_Name_@_0 (FStar.Tactics.NamedView.Uv_Name @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Uv_Name @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Uv_Name_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Uv_Name_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Uv_Succ_@_0 (FStar.Tactics.NamedView.Uv_Succ @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Uv_Succ @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Uv_Succ_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Uv_Succ_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Uv_Unif_@_0 (FStar.Tactics.NamedView.Uv_Unif @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Uv_Unif @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Uv_Unif_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Uv_Unif_@_0))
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
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_BVar @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Uv_BVar @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_BVar @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Uv_BVar))
  :named subterm_ordering_FStar.Tactics.NamedView.Uv_BVar))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Max @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Tactics.NamedView.Uv_Max @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Max @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Uv_Max))
  :named subterm_ordering_FStar.Tactics.NamedView.Uv_Max))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Name @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Uv_Name @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Name @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Uv_Name))
  :named subterm_ordering_FStar.Tactics.NamedView.Uv_Name))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Succ @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Uv_Succ @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Succ @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Uv_Succ))
  :named subterm_ordering_FStar.Tactics.NamedView.Uv_Succ))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Unif @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Uv_Unif @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Unif @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Uv_Unif))
  :named subterm_ordering_FStar.Tactics.NamedView.Uv_Unif))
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
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! ;; def=FStar.Range.fsti(30,4-30,9); use=FStar.Range.fsti(30,4-30,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Range.range @u0) Prims.eqtype)
    :pattern ((FStar.Range.range @u0))
    :qid typing_FStar.Range.range))
  :named typing_FStar.Range.range))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.universe))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe_uvar; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe_uvar (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.universe_uvar))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.universes (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.universes))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.univ_name; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.univ_name (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.univ_name))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.universe; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.universe (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.universe))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_BVar; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_universe_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Uv_BVar @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_BVar @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Uv_BVar))
  :named typing_FStar.Tactics.NamedView.uu___is_Uv_BVar))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Max; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_universe_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Uv_Max @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Max @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Uv_Max))
  :named typing_FStar.Tactics.NamedView.uu___is_Uv_Max))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Name; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_universe_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Uv_Name @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Name @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Uv_Name))
  :named typing_FStar.Tactics.NamedView.uu___is_Uv_Name))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Succ; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_universe_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Uv_Succ @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Succ @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Uv_Succ))
  :named typing_FStar.Tactics.NamedView.uu___is_Uv_Succ))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Unif; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_universe_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Uv_Unif @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Unif @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Uv_Unif))
  :named typing_FStar.Tactics.NamedView.uu___is_Uv_Unif))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(62,4-62,10); use=FStar.Tactics.NamedView.fsti(62,4-62,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_universe_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Uv_Unk @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Unk @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Uv_Unk))
  :named typing_FStar.Tactics.NamedView.uu___is_Uv_Unk))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Zero; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(56,4-56,11); use=FStar.Tactics.NamedView.fsti(56,4-56,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_universe_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Uv_Zero @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Zero @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Uv_Zero))
  :named typing_FStar.Tactics.NamedView.uu___is_Uv_Zero))
; free var typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.Uv_Unk@tok FStar.Tactics.NamedView.named_universe_view)
  :named typing_tok_FStar.Tactics.NamedView.Uv_Unk@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.Uv_Zero@tok FStar.Tactics.NamedView.named_universe_view)
  :named typing_tok_FStar.Tactics.NamedView.Uv_Zero@tok))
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
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Print.universe_to_ast_string (Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Print.universe_to_ast_string@tok () Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: string -> prop
(declare-fun Tm_arrow_782bb211180e831b6cc986b2ccb0cf60 () Term)
; kinding_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_782bb211180e831b6cc986b2ccb0cf60 (Tm_type U_zero))
  :named kinding_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Print.fst(31,50-31,56); use=FStar.Tactics.Print.fst(32,2-39,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
    :qid FStar.Tactics.Print_pre_typing_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
  :named FStar.Tactics.Print_pre_typing_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
; interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Print.fst(31,50-31,56); use=FStar.Tactics.Print.fst(32,2-39,22)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
     (and
      ;; def=FStar.Tactics.Print.fst(31,50-31,56); use=FStar.Tactics.Print.fst(32,2-39,22)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.string) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Print_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
    :qid FStar.Tactics.Print_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
  :named FStar.Tactics.Print_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))


; Encoding query formula : forall (u3131: FStar.Tactics.NamedView.universe).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.string -> Prims.prop)).
;     (forall (r: Prims.string). p r) ==>
;     (forall (k: (_: Prims.string -> Prims.prop)).
;         (forall (r: Prims.string). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: FStar.Tactics.NamedView.named_universe_view)
;             (k: (_: Prims.string -> Prims.prop)).
;             (forall (r: Prims.string). {:pattern Prims.guard_free (k r)} k r) ==>
;             ~(Uv_Zero? r) /\ ~(Uv_Succ? r) /\ ~(Uv_Max? r) /\ ~(Uv_BVar? r) /\ ~(Uv_Name? r) /\
;             ~(Uv_Unif? r) /\ ~(Uv_Unk? r) ==>
;             Prims.l_False))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec universe_to_ast_string’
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
      (HasType @x0 FStar.Tactics.NamedView.universe)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Print.fst(32,2-39,22)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.string))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Print.fst(32,2-39,22)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Print.fst(32,2-39,22)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Print.fst(32,2-39,22)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Print.fst(32,2-39,22)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Print.fst(32,2-39,22)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Print.fst(32,2-39,22)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Print.fst(32,2-39,22)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Print.fst(32,8-32,24)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 FStar.Tactics.NamedView.named_universe_view)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Print.fst(32,2-39,22)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Print.fst(32,2-39,22)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Print.fst(32,2-39,22)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7))
                   ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                   (not
                    ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                    (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Zero @x3)))
                   ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                   (not
                    ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                    (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Succ @x3)))
                   ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                   (not
                    ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                    (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Max @x3)))
                   ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                   (not
                    ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                    (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_BVar @x3)))
                   ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                   (not
                    ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                    (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Name @x3)))
                   ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                   (not
                    ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                    (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Unif @x3)))
                   ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                   (not
                    ;; def=FStar.Tactics.Print.fst(32,8-32,26); use=FStar.Tactics.Print.fst(32,8-32,26)
                    (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Unk @x3))))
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

; QUERY ID: (FStar.Tactics.Print.universe_to_ast_string, 1)
; STATUS: unsat
