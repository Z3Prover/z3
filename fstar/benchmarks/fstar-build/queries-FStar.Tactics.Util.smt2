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
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
(declare-fun uu___207 () Universe)
; universe local constant
(declare-fun uu___206 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.map (Universe Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.map@tok (Universe Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_e4444c478c5974ef3870cce59709b5ca (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(23,12-23,13); use=FStar.Tactics.Util.fst(23,12-23,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Util.fst(23,12-23,13); use=FStar.Tactics.Util.fst(23,12-23,13)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_e4444c478c5974ef3870cce59709b5ca @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_e4444c478c5974ef3870cce59709b5ca @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_e4444c478c5974ef3870cce59709b5ca.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_e4444c478c5974ef3870cce59709b5ca))
  :named non_total_function_typing_Non_total_Tm_arrow_e4444c478c5974ef3870cce59709b5ca))
; _: list 'b -> prop
(declare-fun Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 (Universe Term) Term)
; kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(22,42-22,51); use=FStar.Tactics.Util.fst(23,18-25,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(22,42-22,51); use=FStar.Tactics.Util.fst(23,18-25,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3)))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(22,42-22,51); use=FStar.Tactics.Util.fst(23,18-25,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2))
     (and
      ;; def=FStar.Tactics.Util.fst(22,42-22,51); use=FStar.Tactics.Util.fst(23,18-25,26)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.list @u1 @x2)) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2)))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))

; Encoding query formula : forall ('a: Type) ('b: Type) (f: (_: 'a -> FStar.Tactics.Effect.Tac 'b)) (x: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.list 'b -> Prims.prop)).
;     (forall (r: Prims.list 'b). p r) ==>
;     (forall (k: (_: Prims.list 'b -> Prims.prop)).
;         (forall (r: Prims.list 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? x) /\ ~(Cons? x) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec map’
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
       (HasType @x0 (Tm_type uu___207))
       (HasType @x1 (Tm_type uu___206))
       (HasType @x2 (Non_total_Tm_arrow_e4444c478c5974ef3870cce59709b5ca @x0 @x1))
       (HasType @x3 (Prims.list uu___207 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___206 @x1))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(23,18-25,26)
          (forall ((@x5 Term))
           (! (implies
             (or label_1 (HasType @x5 (Prims.list uu___206 @x1)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(23,18-25,26)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(23,18-25,26)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(23,18-25,26)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(23,18-25,26)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___206 @x1))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(23,18-25,26)
             (forall ((@x6 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(23,18-25,26)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(23,18-25,26)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=FStar.Tactics.Util.fst(23,14-23,15); use=FStar.Tactics.Util.fst(23,24-23,25)
             (not
              ;; def=FStar.Tactics.Util.fst(23,14-23,15); use=FStar.Tactics.Util.fst(23,24-23,25)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___207 @x0 @x3)))
             ;; def=FStar.Tactics.Util.fst(23,14-23,15); use=FStar.Tactics.Util.fst(23,24-23,25)
             (not
              ;; def=FStar.Tactics.Util.fst(23,14-23,15); use=FStar.Tactics.Util.fst(23,24-23,25)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___207 @x0 @x3))))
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

; QUERY ID: (FStar.Tactics.Util.map, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___288 () Universe)
; universe local constant
(declare-fun uu___287 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.concatMap (Universe Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.concatMap@tok (Universe Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_f75459095cd54c6ac5a5172c6864aa27 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(27,23-27,42); use=FStar.Tactics.Util.fst(27,23-27,42)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Util.fst(27,23-27,42); use=FStar.Tactics.Util.fst(27,23-27,42)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_f75459095cd54c6ac5a5172c6864aa27 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_f75459095cd54c6ac5a5172c6864aa27 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_f75459095cd54c6ac5a5172c6864aa27.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_f75459095cd54c6ac5a5172c6864aa27))
  :named non_total_function_typing_Non_total_Tm_arrow_f75459095cd54c6ac5a5172c6864aa27))
; _: list 'b -> prop
(declare-fun Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 (Universe Term) Term)
; kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(27,64-27,73); use=FStar.Tactics.Util.fst(28,2-30,33)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(27,64-27,73); use=FStar.Tactics.Util.fst(28,2-30,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3)))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(27,64-27,73); use=FStar.Tactics.Util.fst(28,2-30,33)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2))
     (and
      ;; def=FStar.Tactics.Util.fst(27,64-27,73); use=FStar.Tactics.Util.fst(28,2-30,33)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.list @u1 @x2)) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2)))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))

; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (f: (_: 'a -> FStar.Tactics.Effect.Tac (Prims.list 'b)))
;   (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.list 'b -> Prims.prop)).
;     (forall (r: Prims.list 'b). p r) ==>
;     (forall (k: (_: Prims.list 'b -> Prims.prop)).
;         (forall (r: Prims.list 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec concatMap’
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
       (HasType @x0 (Tm_type uu___288))
       (HasType @x1 (Tm_type uu___287))
       (HasType @x2 (Non_total_Tm_arrow_f75459095cd54c6ac5a5172c6864aa27 @x0 @x1))
       (HasType @x3 (Prims.list uu___288 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___287 @x1))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(28,2-30,33)
          (forall ((@x5 Term))
           (! (implies
             (or label_1 (HasType @x5 (Prims.list uu___287 @x1)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(28,2-30,33)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(28,2-30,33)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(28,2-30,33)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(28,2-30,33)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___287 @x1))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(28,2-30,33)
             (forall ((@x6 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(28,2-30,33)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(28,2-30,33)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=FStar.Tactics.Util.fst(27,45-27,46); use=FStar.Tactics.Util.fst(28,8-28,9)
             (not
              ;; def=FStar.Tactics.Util.fst(27,45-27,46); use=FStar.Tactics.Util.fst(28,8-28,9)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___288 @x0 @x3)))
             ;; def=FStar.Tactics.Util.fst(27,45-27,46); use=FStar.Tactics.Util.fst(28,8-28,9)
             (not
              ;; def=FStar.Tactics.Util.fst(27,45-27,46); use=FStar.Tactics.Util.fst(28,8-28,9)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___288 @x0 @x3))))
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

; QUERY ID: (FStar.Tactics.Util.concatMap, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
(declare-fun uu___235 () Universe)
; universe local constant
(declare-fun uu___234 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.__mapi (Universe Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.__mapi@tok (Universe Universe) Term)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_0ce2ec247ab63ec9662180610ce16962 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(32,20-33,16); use=FStar.Tactics.Util.fst(33,8-33,16)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Util.fst(32,20-33,16); use=FStar.Tactics.Util.fst(33,8-33,16)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_0ce2ec247ab63ec9662180610ce16962 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0ce2ec247ab63ec9662180610ce16962 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0ce2ec247ab63ec9662180610ce16962.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0ce2ec247ab63ec9662180610ce16962))
  :named non_total_function_typing_Non_total_Tm_arrow_0ce2ec247ab63ec9662180610ce16962))
; _: list 'b -> prop
(declare-fun Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 (Universe Term) Term)
; kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(32,59-32,68); use=FStar.Tactics.Util.fst(33,23-35,37)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(32,59-32,68); use=FStar.Tactics.Util.fst(33,23-35,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3)))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(32,59-32,68); use=FStar.Tactics.Util.fst(33,23-35,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2))
     (and
      ;; def=FStar.Tactics.Util.fst(32,59-32,68); use=FStar.Tactics.Util.fst(33,23-35,37)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.list @u1 @x2)) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2)))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))






; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (i: Prims.nat)
;   (f: (_: Prims.nat -> _: 'a -> FStar.Tactics.Effect.Tac 'b))
;   (x: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.list 'b -> Prims.prop)).
;     (forall (r: Prims.list 'b). p r) ==>
;     (forall (k: (_: Prims.list 'b -> Prims.prop)).
;         (forall (r: Prims.list 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;         (~(Nil? x) /\ ~(Cons? x) ==> Prims.l_False) /\
;         (forall (k: (_: Prims.list 'b -> Prims.prop)).
;             (forall (r: Prims.list 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;             ~(Nil? x) ==>
;             (forall (x: 'a) (x: Prims.list 'a) (k: (_: Prims.list 'b -> Prims.prop)).
;                 (forall (r: Prims.list 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;                 x == x :: x ==>
;                 (forall (k: (_: Prims.list 'b -> Prims.prop)).
;                     (forall (r: Prims.list 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;                     (forall (r: 'b) (k: (_: Prims.list 'b -> Prims.prop)).
;                         (forall (r: Prims.list 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;                         (forall (k: (_: Prims.list 'b -> Prims.prop)).
;                             (forall (r: Prims.list 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;                             i + 1 >= 0))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec __mapi’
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
       (HasType @x0 (Tm_type uu___235))
       (HasType @x1 (Tm_type uu___234))
       (HasType @x2 Prims.nat)
       (HasType @x3 (Non_total_Tm_arrow_0ce2ec247ab63ec9662180610ce16962 @x0 @x1))
       (HasType @x4 (Prims.list uu___235 @x0)))
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___234 @x1))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(33,23-35,37)
          (forall ((@x6 Term))
           (! (implies
             (or label_1 (HasType @x6 (Prims.list uu___234 @x1)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(33,23-35,37)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(33,23-35,37)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(33,23-35,37)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(33,23-35,37)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___234 @x1))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(33,23-35,37)
             (forall ((@x7 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(33,23-35,37)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(33,23-35,37)
                (ApplyTT @x6 @x7))
               :pattern ((ApplyTT @x6 @x7))
               :qid @query.4)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.Util.fst(33,23-35,37)
            (and
             (implies
              ;; def=FStar.Tactics.Util.fst(33,19-33,20); use=FStar.Tactics.Util.fst(33,29-33,30)
              (and
               ;; def=FStar.Tactics.Util.fst(33,19-33,20); use=FStar.Tactics.Util.fst(33,29-33,30)
               (not
                ;; def=FStar.Tactics.Util.fst(33,19-33,20); use=FStar.Tactics.Util.fst(33,29-33,30)
                (BoxBool_proj_0 (Prims.uu___is_Nil uu___235 @x0 @x4)))
               ;; def=FStar.Tactics.Util.fst(33,19-33,20); use=FStar.Tactics.Util.fst(33,29-33,30)
               (not
                ;; def=FStar.Tactics.Util.fst(33,19-33,20); use=FStar.Tactics.Util.fst(33,29-33,30)
                (BoxBool_proj_0 (Prims.uu___is_Cons uu___235 @x0 @x4))))
              label_2)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___234 @x1))
                 ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(33,23-35,37)
                 (forall ((@x8 Term))
                  (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(33,23-35,37)
                   (Valid
                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(33,23-35,37)
                    (ApplyTT @x7 @x8))
                   :pattern ((ApplyTT @x7 @x8))
                   :qid @query.6))
                 ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.Util.fst(33,23-35,37)
                 (not
                  ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Util.fst(33,23-35,37)
                  (BoxBool_proj_0 (Prims.uu___is_Nil uu___235 @x0 @x4))))
                ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Util.fst(33,23-35,37)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType @x8 @x0)
                   ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Util.fst(33,23-35,37)
                   (forall ((@x9 Term))
                    (! (implies
                      (HasType @x9 (Prims.list uu___235 @x0))
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType @x10 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___234 @x1))
                          ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(33,23-35,37)
                          (forall ((@x11 Term))
                           (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(33,23-35,37)
                            (Valid
                             ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(33,23-35,37)
                             (ApplyTT @x10 @x11))
                            :pattern ((ApplyTT @x10 @x11))
                            :qid @query.10))
                          ;; def=FStar.Tactics.Util.fst(33,19-35,9); use=FStar.Tactics.Util.fst(33,29-35,9)
                          (= @x4 (Prims.Cons uu___235 @x0 @x8 @x9)))
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType @x11 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___234 @x1))
                             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(33,23-35,37)
                             (forall ((@x12 Term))
                              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(33,23-35,37)
                               (Valid
                                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(33,23-35,37)
                                (ApplyTT @x11 @x12))
                               :pattern ((ApplyTT @x11 @x12))
                               :qid @query.12)))
                            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(35,13-35,14)
                            (forall ((@x12 Term))
                             (! (implies
                               (HasType @x12 @x1)
                               (forall ((@x13 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x13
                                    (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___234 @x1))
                                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(33,23-35,37)
                                   (forall ((@x14 Term))
                                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(33,23-35,37)
                                     (Valid
                                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(33,23-35,37)
                                      (ApplyTT @x13 @x14))
                                     :pattern ((ApplyTT @x13 @x14))
                                     :qid @query.15)))
                                  (forall ((@x14 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x14
                                       (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___234 @x1))
                                      ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(33,23-35,37)
                                      (forall ((@x15 Term))
                                       (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(33,23-35,37)
                                        (Valid
                                         ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(33,23-35,37)
                                         (ApplyTT @x14 @x15))
                                        :pattern ((ApplyTT @x14 @x15))
                                        :qid @query.17)))
                                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.Util.fst(35,27-35,32)
                                     (or
                                      label_3
                                      ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.Util.fst(35,27-35,32)
                                      (>=
                                       (BoxInt_proj_0 (Prims.op_Addition @x2 (BoxInt 1)))
                                       (BoxInt_proj_0 (BoxInt 0)))))
                                    :qid @query.16)))
                                 :qid @query.14)))
                              :qid @query.13)))
                           :qid @query.11)))
                        :qid @query.9)))
                     :qid @query.8)))
                  :qid @query.7)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.Util.__mapi, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.unit () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___161 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.iter (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.iter@tok (Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_5d5a127b5fa5aa9da7c27573d9515e14 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(40,22-41,14); use=FStar.Tactics.Util.fst(41,8-41,14)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Util.fst(40,22-41,14); use=FStar.Tactics.Util.fst(41,8-41,14)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_5d5a127b5fa5aa9da7c27573d9515e14 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_5d5a127b5fa5aa9da7c27573d9515e14 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_5d5a127b5fa5aa9da7c27573d9515e14.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_5d5a127b5fa5aa9da7c27573d9515e14))
  :named non_total_function_typing_Non_total_Tm_arrow_5d5a127b5fa5aa9da7c27573d9515e14))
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
 (! ;; def=FStar.Tactics.Util.fst(40,46-40,50); use=FStar.Tactics.Util.fst(41,19-43,27)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(40,46-40,50); use=FStar.Tactics.Util.fst(41,19-43,27)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.Util.fst(40,46-40,50); use=FStar.Tactics.Util.fst(41,19-43,27)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))

; Encoding query formula : forall ('a: Type) (f: (_: 'a -> FStar.Tactics.Effect.Tac Prims.unit)) (x: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? x) /\ ~(Cons? x) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec iter’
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
       (HasType @x0 (Tm_type uu___161))
       (HasType @x1 (Non_total_Tm_arrow_5d5a127b5fa5aa9da7c27573d9515e14 @x0))
       (HasType @x2 (Prims.list uu___161 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(41,19-43,27)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(41,19-43,27)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(41,19-43,27)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(41,19-43,27)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(41,19-43,27)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(41,19-43,27)
             (forall ((@x5 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(41,19-43,27)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(41,19-43,27)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.Tactics.Util.fst(41,15-41,16); use=FStar.Tactics.Util.fst(41,25-41,26)
             (not
              ;; def=FStar.Tactics.Util.fst(41,15-41,16); use=FStar.Tactics.Util.fst(41,25-41,26)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___161 @x0 @x2)))
             ;; def=FStar.Tactics.Util.fst(41,15-41,16); use=FStar.Tactics.Util.fst(41,25-41,26)
             (not
              ;; def=FStar.Tactics.Util.fst(41,15-41,16); use=FStar.Tactics.Util.fst(41,25-41,26)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___161 @x0 @x2))))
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

; QUERY ID: (FStar.Tactics.Util.iter, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___186 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.iteri_aux (Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.iteri_aux@tok (Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_0abcf7b2bdabcfb0b70641e084234834 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(45,23-46,19); use=FStar.Tactics.Util.fst(46,8-46,19)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Util.fst(45,23-46,19); use=FStar.Tactics.Util.fst(46,8-46,19)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_0abcf7b2bdabcfb0b70641e084234834 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0abcf7b2bdabcfb0b70641e084234834 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0abcf7b2bdabcfb0b70641e084234834.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0abcf7b2bdabcfb0b70641e084234834))
  :named non_total_function_typing_Non_total_Tm_arrow_0abcf7b2bdabcfb0b70641e084234834))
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
 (! ;; def=FStar.Tactics.Util.fst(45,64-45,68); use=FStar.Tactics.Util.fst(46,26-48,40)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(45,64-45,68); use=FStar.Tactics.Util.fst(46,26-48,40)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.Util.fst(45,64-45,68); use=FStar.Tactics.Util.fst(46,26-48,40)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))

; Encoding query formula : forall ('a: Type)
;   (i: Prims.int)
;   (f: (_: Prims.int -> _: 'a -> FStar.Tactics.Effect.Tac Prims.unit))
;   (x: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? x) /\ ~(Cons? x) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec iteri_aux’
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
       (HasType @x0 (Tm_type uu___186))
       (HasType @x1 Prims.int)
       (HasType @x2 (Non_total_Tm_arrow_0abcf7b2bdabcfb0b70641e084234834 @x0))
       (HasType @x3 (Prims.list uu___186 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(46,26-48,40)
          (forall ((@x5 Term))
           (! (implies
             (or label_1 (HasType @x5 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(46,26-48,40)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(46,26-48,40)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(46,26-48,40)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(46,26-48,40)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(46,26-48,40)
             (forall ((@x6 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(46,26-48,40)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(46,26-48,40)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=FStar.Tactics.Util.fst(46,22-46,23); use=FStar.Tactics.Util.fst(46,32-46,33)
             (not
              ;; def=FStar.Tactics.Util.fst(46,22-46,23); use=FStar.Tactics.Util.fst(46,32-46,33)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___186 @x0 @x3)))
             ;; def=FStar.Tactics.Util.fst(46,22-46,23); use=FStar.Tactics.Util.fst(46,32-46,33)
             (not
              ;; def=FStar.Tactics.Util.fst(46,22-46,23); use=FStar.Tactics.Util.fst(46,32-46,33)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___186 @x0 @x3))))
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

; QUERY ID: (FStar.Tactics.Util.iteri_aux, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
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
(declare-fun uu___194 () Universe)
; universe local constant
(declare-fun uu___193 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.fold_left (Universe Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.fold_left@tok (Universe Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_6846da3ac17803c7b3d191c8162612c2 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(54,18-54,19); use=FStar.Tactics.Util.fst(54,18-54,19)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Util.fst(54,18-54,19); use=FStar.Tactics.Util.fst(54,18-54,19)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_6846da3ac17803c7b3d191c8162612c2 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_6846da3ac17803c7b3d191c8162612c2 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_6846da3ac17803c7b3d191c8162612c2.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_6846da3ac17803c7b3d191c8162612c2))
  :named non_total_function_typing_Non_total_Tm_arrow_6846da3ac17803c7b3d191c8162612c2))


; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (f: (_: 'a -> _: 'b -> FStar.Tactics.Effect.Tac 'a))
;   (x: 'a)
;   (l: Prims.list 'b).
;   (* - Could not prove post-condition *)
;   forall (p: (_: 'a -> Prims.prop)).
;     (forall (r: 'a). p r) ==>
;     (forall (k: (_: 'a -> Prims.prop)).
;         (forall (r: 'a). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_left’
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
       (HasType @x0 (Tm_type uu___194))
       (HasType @x1 (Tm_type uu___193))
       (HasType @x2 (Non_total_Tm_arrow_6846da3ac17803c7b3d191c8162612c2 @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (Prims.list uu___193 @x1)))
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___194))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(54,26-56,37)
          (forall ((@x6 Term))
           (! (implies
             (or label_1 (HasType @x6 @x0))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(54,26-56,37)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(54,26-56,37)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(54,26-56,37)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(54,26-56,37)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___194))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(54,26-56,37)
             (forall ((@x7 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(54,26-56,37)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(54,26-56,37)
                (ApplyTT @x6 @x7))
               :pattern ((ApplyTT @x6 @x7))
               :qid @query.4))
             ;; def=FStar.Tactics.Util.fst(54,22-54,23); use=FStar.Tactics.Util.fst(54,32-54,33)
             (not
              ;; def=FStar.Tactics.Util.fst(54,22-54,23); use=FStar.Tactics.Util.fst(54,32-54,33)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___193 @x1 @x4)))
             ;; def=FStar.Tactics.Util.fst(54,22-54,23); use=FStar.Tactics.Util.fst(54,32-54,33)
             (not
              ;; def=FStar.Tactics.Util.fst(54,22-54,23); use=FStar.Tactics.Util.fst(54,32-54,33)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___193 @x1 @x4))))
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

; QUERY ID: (FStar.Tactics.Util.fold_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___189 () Universe)
; universe local constant
(declare-fun uu___188 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.fold_right (Universe Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.fold_right@tok (Universe Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_0d48884cab0fce12948441ffc2da54a5 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(59,19-59,20); use=FStar.Tactics.Util.fst(59,19-59,20)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Util.fst(59,19-59,20); use=FStar.Tactics.Util.fst(59,19-59,20)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_0d48884cab0fce12948441ffc2da54a5 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0d48884cab0fce12948441ffc2da54a5 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0d48884cab0fce12948441ffc2da54a5.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0d48884cab0fce12948441ffc2da54a5))
  :named non_total_function_typing_Non_total_Tm_arrow_0d48884cab0fce12948441ffc2da54a5))


; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (f: (_: 'a -> _: 'b -> FStar.Tactics.Effect.Tac 'b))
;   (l: Prims.list 'a)
;   (x: 'b).
;   (* - Could not prove post-condition *)
;   forall (p: (_: 'b -> Prims.prop)).
;     (forall (r: 'b). p r) ==>
;     (forall (k: (_: 'b -> Prims.prop)).
;         (forall (r: 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_right’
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
       (HasType @x0 (Tm_type uu___189))
       (HasType @x1 (Tm_type uu___188))
       (HasType @x2 (Non_total_Tm_arrow_0d48884cab0fce12948441ffc2da54a5 @x0 @x1))
       (HasType @x3 (Prims.list uu___189 @x0))
       (HasType @x4 @x1))
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 uu___188))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(59,27-61,38)
          (forall ((@x6 Term))
           (! (implies
             (or label_1 (HasType @x6 @x1))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(59,27-61,38)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(59,27-61,38)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(59,27-61,38)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(59,27-61,38)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 uu___188))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(59,27-61,38)
             (forall ((@x7 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(59,27-61,38)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(59,27-61,38)
                (ApplyTT @x6 @x7))
               :pattern ((ApplyTT @x6 @x7))
               :qid @query.4))
             ;; def=FStar.Tactics.Util.fst(59,21-59,22); use=FStar.Tactics.Util.fst(59,33-59,34)
             (not
              ;; def=FStar.Tactics.Util.fst(59,21-59,22); use=FStar.Tactics.Util.fst(59,33-59,34)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___189 @x0 @x3)))
             ;; def=FStar.Tactics.Util.fst(59,21-59,22); use=FStar.Tactics.Util.fst(59,33-59,34)
             (not
              ;; def=FStar.Tactics.Util.fst(59,21-59,22); use=FStar.Tactics.Util.fst(59,33-59,34)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___189 @x0 @x3))))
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

; QUERY ID: (FStar.Tactics.Util.fold_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___244 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.filter (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.filter@tok (Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(69,23-70,16); use=FStar.Tactics.Util.fst(70,8-70,16)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Util.fst(69,23-70,16); use=FStar.Tactics.Util.fst(70,8-70,16)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542))
  :named non_total_function_typing_Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542))
; _: list 'a -> prop
(declare-fun Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 (Universe Term) Term)
; kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(69,47-69,56); use=FStar.Tactics.Util.fst(70,19-72,61)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(69,47-69,56); use=FStar.Tactics.Util.fst(70,19-72,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3)))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(69,47-69,56); use=FStar.Tactics.Util.fst(70,19-72,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2))
     (and
      ;; def=FStar.Tactics.Util.fst(69,47-69,56); use=FStar.Tactics.Util.fst(70,19-72,61)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.list @u1 @x2)) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2)))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))

; Encoding query formula : forall ('a: Type) (f: (_: 'a -> FStar.Tactics.Effect.Tac Prims.bool)) (_: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.list 'a -> Prims.prop)).
;     (forall (r: Prims.list 'a). p r) ==>
;     (forall (k: (_: Prims.list 'a -> Prims.prop)).
;         (forall (r: Prims.list 'a). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec filter’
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
       (HasType @x0 (Tm_type uu___244))
       (HasType @x1 (Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542 @x0))
       (HasType @x2 (Prims.list uu___244 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___244 @x0))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(70,19-72,61)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 (Prims.list uu___244 @x0)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(70,19-72,61)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(70,19-72,61)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(70,19-72,61)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(70,19-72,61)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___244 @x0))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(70,19-72,61)
             (forall ((@x5 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(70,19-72,61)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(70,19-72,61)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.Tactics.Util.fst(70,19-72,61); use=FStar.Tactics.Util.fst(70,19-72,61)
             (not
              ;; def=FStar.Tactics.Util.fst(70,19-72,61); use=FStar.Tactics.Util.fst(70,19-72,61)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___244 @x0 @x2)))
             ;; def=FStar.Tactics.Util.fst(70,19-72,61); use=FStar.Tactics.Util.fst(70,19-72,61)
             (not
              ;; def=FStar.Tactics.Util.fst(70,19-72,61); use=FStar.Tactics.Util.fst(70,19-72,61)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___244 @x0 @x2))))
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

; QUERY ID: (FStar.Tactics.Util.filter, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(push) ;; push{1
; universe local constant
(declare-fun uu___349 () Universe)
; universe local constant
(declare-fun uu___348 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.filter_map_acc (Universe Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.filter_map_acc@tok (Universe Universe) Term)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_c7be7824bbd3abd46e81d81c74d09f71 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(74,34-74,55); use=FStar.Tactics.Util.fst(74,34-74,55)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Util.fst(74,34-74,55); use=FStar.Tactics.Util.fst(74,34-74,55)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_c7be7824bbd3abd46e81d81c74d09f71 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_c7be7824bbd3abd46e81d81c74d09f71 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_c7be7824bbd3abd46e81d81c74d09f71.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_c7be7824bbd3abd46e81d81c74d09f71))
  :named non_total_function_typing_Non_total_Tm_arrow_c7be7824bbd3abd46e81d81c74d09f71))
; _: list 'b -> prop
(declare-fun Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 (Universe Term) Term)
; kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(75,10-75,19); use=FStar.Tactics.Util.fst(76,2-84,33)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(75,10-75,19); use=FStar.Tactics.Util.fst(76,2-84,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3)))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(75,10-75,19); use=FStar.Tactics.Util.fst(76,2-84,33)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2))
     (and
      ;; def=FStar.Tactics.Util.fst(75,10-75,19); use=FStar.Tactics.Util.fst(76,2-84,33)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.list @u1 @x2)) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2)))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))





; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (f: (_: 'a -> FStar.Tactics.Effect.Tac (FStar.Pervasives.Native.option 'b)))
;   (acc: Prims.list 'b)
;   (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.list 'b -> Prims.prop)).
;     (forall (r: Prims.list 'b). p r) ==>
;     (forall (k: (_: Prims.list 'b -> Prims.prop)).
;         (forall (r: Prims.list 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;         (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;         (forall (k: (_: Prims.list 'b -> Prims.prop)).
;             (forall (r: Prims.list 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;             ~(Nil? l) ==>
;             (forall (x: 'a) (x: Prims.list 'a) (k: (_: Prims.list 'b -> Prims.prop)).
;                 (forall (r: Prims.list 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;                 l == x :: x ==>
;                 (forall (k: (_: Prims.list 'b -> Prims.prop)).
;                     (forall (r: Prims.list 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;                     (forall (r: FStar.Pervasives.Native.option 'b)
;                         (k: (_: Prims.list 'b -> Prims.prop)).
;                         (forall (r: Prims.list 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;                         ~(Some? r) /\ ~(None? r) ==> Prims.l_False)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec filter_map_acc’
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
       (HasType @x0 (Tm_type uu___349))
       (HasType @x1 (Tm_type uu___348))
       (HasType @x2 (Non_total_Tm_arrow_c7be7824bbd3abd46e81d81c74d09f71 @x0 @x1))
       (HasType @x3 (Prims.list uu___348 @x1))
       (HasType @x4 (Prims.list uu___349 @x0)))
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___348 @x1))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(76,2-84,33)
          (forall ((@x6 Term))
           (! (implies
             (or label_1 (HasType @x6 (Prims.list uu___348 @x1)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(76,2-84,33)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(76,2-84,33)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(76,2-84,33)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(76,2-84,33)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___348 @x1))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(76,2-84,33)
             (forall ((@x7 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(76,2-84,33)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(76,2-84,33)
                (ApplyTT @x6 @x7))
               :pattern ((ApplyTT @x6 @x7))
               :qid @query.4)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.Util.fst(76,2-84,33)
            (and
             (implies
              ;; def=FStar.Tactics.Util.fst(74,72-74,73); use=FStar.Tactics.Util.fst(76,8-76,9)
              (and
               ;; def=FStar.Tactics.Util.fst(74,72-74,73); use=FStar.Tactics.Util.fst(76,8-76,9)
               (not
                ;; def=FStar.Tactics.Util.fst(74,72-74,73); use=FStar.Tactics.Util.fst(76,8-76,9)
                (BoxBool_proj_0 (Prims.uu___is_Nil uu___349 @x0 @x4)))
               ;; def=FStar.Tactics.Util.fst(74,72-74,73); use=FStar.Tactics.Util.fst(76,8-76,9)
               (not
                ;; def=FStar.Tactics.Util.fst(74,72-74,73); use=FStar.Tactics.Util.fst(76,8-76,9)
                (BoxBool_proj_0 (Prims.uu___is_Cons uu___349 @x0 @x4))))
              label_2)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___348 @x1))
                 ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(76,2-84,33)
                 (forall ((@x8 Term))
                  (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(76,2-84,33)
                   (Valid
                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(76,2-84,33)
                    (ApplyTT @x7 @x8))
                   :pattern ((ApplyTT @x7 @x8))
                   :qid @query.6))
                 ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.Util.fst(76,2-84,33)
                 (not
                  ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Util.fst(76,2-84,33)
                  (BoxBool_proj_0 (Prims.uu___is_Nil uu___349 @x0 @x4))))
                ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Util.fst(76,2-84,33)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType @x8 @x0)
                   ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Util.fst(76,2-84,33)
                   (forall ((@x9 Term))
                    (! (implies
                      (HasType @x9 (Prims.list uu___349 @x0))
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType @x10 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___348 @x1))
                          ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(76,2-84,33)
                          (forall ((@x11 Term))
                           (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(76,2-84,33)
                            (Valid
                             ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(76,2-84,33)
                             (ApplyTT @x10 @x11))
                            :pattern ((ApplyTT @x10 @x11))
                            :qid @query.10))
                          ;; def=FStar.Tactics.Util.fst(74,72-79,12); use=FStar.Tactics.Util.fst(76,8-79,12)
                          (= @x4 (Prims.Cons uu___349 @x0 @x8 @x9)))
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType @x11 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___348 @x1))
                             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(76,2-84,33)
                             (forall ((@x12 Term))
                              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(76,2-84,33)
                               (Valid
                                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(76,2-84,33)
                                (ApplyTT @x11 @x12))
                               :pattern ((ApplyTT @x11 @x12))
                               :qid @query.12)))
                            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(80,12-80,13)
                            (forall ((@x12 Term))
                             (! (implies
                               (HasType @x12 (FStar.Pervasives.Native.option uu___348 @x1))
                               (forall ((@x13 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x13
                                    (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___348 @x1))
                                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(76,2-84,33)
                                   (forall ((@x14 Term))
                                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(76,2-84,33)
                                     (Valid
                                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(76,2-84,33)
                                      (ApplyTT @x13 @x14))
                                     :pattern ((ApplyTT @x13 @x14))
                                     :qid @query.15))
                                   ;; def=FStar.Tactics.Util.fst(80,12-80,16); use=FStar.Tactics.Util.fst(80,12-80,16)
                                   (not
                                    ;; def=FStar.Tactics.Util.fst(80,12-80,16); use=FStar.Tactics.Util.fst(80,12-80,16)
                                    (BoxBool_proj_0
                                     (FStar.Pervasives.Native.uu___is_Some uu___348 @x1 @x12)))
                                   ;; def=FStar.Tactics.Util.fst(80,12-80,16); use=FStar.Tactics.Util.fst(80,12-80,16)
                                   (not
                                    ;; def=FStar.Tactics.Util.fst(80,12-80,16); use=FStar.Tactics.Util.fst(80,12-80,16)
                                    (BoxBool_proj_0
                                     (FStar.Pervasives.Native.uu___is_None uu___348 @x1 @x12))))
                                  label_3)
                                 :qid @query.14)))
                              :qid @query.13)))
                           :qid @query.11)))
                        :qid @query.9)))
                     :qid @query.8)))
                  :qid @query.7)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.Util.filter_map_acc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___214 () Universe)
; universe local constant
(declare-fun uu___213 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.tryPick (Universe Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.tryPick@tok (Universe Universe) Term)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_d0c15a7c5b4bd83db7ff2d2b2d0040c6 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(89,24-90,17); use=FStar.Tactics.Util.fst(90,8-90,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Util.fst(89,24-90,17); use=FStar.Tactics.Util.fst(90,8-90,17)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_d0c15a7c5b4bd83db7ff2d2b2d0040c6 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_d0c15a7c5b4bd83db7ff2d2b2d0040c6 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_d0c15a7c5b4bd83db7ff2d2b2d0040c6.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_d0c15a7c5b4bd83db7ff2d2b2d0040c6))
  :named non_total_function_typing_Non_total_Tm_arrow_d0c15a7c5b4bd83db7ff2d2b2d0040c6))
; _: option 'b -> prop
(declare-fun Tm_arrow_87a9556ad7722a7656e443078eabba4e (Universe Term) Term)
; kinding_Tm_arrow_87a9556ad7722a7656e443078eabba4e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(89,55-89,66); use=FStar.Tactics.Util.fst(90,22-95,31)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
  :named kinding_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(89,55-89,66); use=FStar.Tactics.Util.fst(90,22-95,31)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u2 @x3)))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
; interpretation_Tm_arrow_87a9556ad7722a7656e443078eabba4e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(89,55-89,66); use=FStar.Tactics.Util.fst(90,22-95,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u1 @x2))
     (and
      ;; def=FStar.Tactics.Util.fst(89,55-89,66); use=FStar.Tactics.Util.fst(90,22-95,31)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Pervasives.Native.option @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_87a9556ad7722a7656e443078eabba4e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u1 @x2)))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_87a9556ad7722a7656e443078eabba4e))





; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (f: (_: 'a -> FStar.Tactics.Effect.Tac (FStar.Pervasives.Native.option 'b)))
;   (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Pervasives.Native.option 'b -> Prims.prop)).
;     (forall (r: FStar.Pervasives.Native.option 'b). p r) ==>
;     (forall (k: (_: FStar.Pervasives.Native.option 'b -> Prims.prop)).
;         (forall (r: FStar.Pervasives.Native.option 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;         (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;         (forall (k: (_: FStar.Pervasives.Native.option 'b -> Prims.prop)).
;             (forall (r: FStar.Pervasives.Native.option 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;             ~(Nil? l) ==>
;             (forall (x: 'a)
;                 (x: Prims.list 'a)
;                 (k: (_: FStar.Pervasives.Native.option 'b -> Prims.prop)).
;                 (forall (r: FStar.Pervasives.Native.option 'b). {:pattern Prims.guard_free (k r)}
;                     k r) ==>
;                 l == x :: x ==>
;                 (forall (k: (_: FStar.Pervasives.Native.option 'b -> Prims.prop)).
;                     (forall (r: FStar.Pervasives.Native.option 'b).
;                         {:pattern Prims.guard_free (k r)}
;                         k r) ==>
;                     (forall (r: FStar.Pervasives.Native.option 'b)
;                         (k: (_: FStar.Pervasives.Native.option 'b -> Prims.prop)).
;                         (forall (r: FStar.Pervasives.Native.option 'b).
;                             {:pattern Prims.guard_free (k r)}
;                             k r) ==>
;                         ~(Some? r) /\ ~(None? r) ==> Prims.l_False)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec tryPick’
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
       (HasType @x0 (Tm_type uu___214))
       (HasType @x1 (Tm_type uu___213))
       (HasType @x2 (Non_total_Tm_arrow_d0c15a7c5b4bd83db7ff2d2b2d0040c6 @x0 @x1))
       (HasType @x3 (Prims.list uu___214 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_arrow_87a9556ad7722a7656e443078eabba4e uu___213 @x1))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(90,22-95,31)
          (forall ((@x5 Term))
           (! (implies
             (or label_1 (HasType @x5 (FStar.Pervasives.Native.option uu___213 @x1)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(90,22-95,31)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(90,22-95,31)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(90,22-95,31)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(90,22-95,31)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Tm_arrow_87a9556ad7722a7656e443078eabba4e uu___213 @x1))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(90,22-95,31)
             (forall ((@x6 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(90,22-95,31)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(90,22-95,31)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.Util.fst(90,22-95,31)
            (and
             (implies
              ;; def=FStar.Tactics.Util.fst(90,18-90,19); use=FStar.Tactics.Util.fst(90,28-90,29)
              (and
               ;; def=FStar.Tactics.Util.fst(90,18-90,19); use=FStar.Tactics.Util.fst(90,28-90,29)
               (not
                ;; def=FStar.Tactics.Util.fst(90,18-90,19); use=FStar.Tactics.Util.fst(90,28-90,29)
                (BoxBool_proj_0 (Prims.uu___is_Nil uu___214 @x0 @x3)))
               ;; def=FStar.Tactics.Util.fst(90,18-90,19); use=FStar.Tactics.Util.fst(90,28-90,29)
               (not
                ;; def=FStar.Tactics.Util.fst(90,18-90,19); use=FStar.Tactics.Util.fst(90,28-90,29)
                (BoxBool_proj_0 (Prims.uu___is_Cons uu___214 @x0 @x3))))
              label_2)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (Tm_arrow_87a9556ad7722a7656e443078eabba4e uu___213 @x1))
                 ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(90,22-95,31)
                 (forall ((@x7 Term))
                  (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(90,22-95,31)
                   (Valid
                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(90,22-95,31)
                    (ApplyTT @x6 @x7))
                   :pattern ((ApplyTT @x6 @x7))
                   :qid @query.6))
                 ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.Util.fst(90,22-95,31)
                 (not
                  ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Util.fst(90,22-95,31)
                  (BoxBool_proj_0 (Prims.uu___is_Nil uu___214 @x0 @x3))))
                ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Util.fst(90,22-95,31)
                (forall ((@x7 Term))
                 (! (implies
                   (HasType @x7 @x0)
                   ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Util.fst(90,22-95,31)
                   (forall ((@x8 Term))
                    (! (implies
                      (HasType @x8 (Prims.list uu___214 @x0))
                      (forall ((@x9 Term))
                       (! (implies
                         (and
                          (HasType @x9 (Tm_arrow_87a9556ad7722a7656e443078eabba4e uu___213 @x1))
                          ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(90,22-95,31)
                          (forall ((@x10 Term))
                           (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(90,22-95,31)
                            (Valid
                             ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(90,22-95,31)
                             (ApplyTT @x9 @x10))
                            :pattern ((ApplyTT @x9 @x10))
                            :qid @query.10))
                          ;; def=FStar.Tactics.Util.fst(90,18-92,12); use=FStar.Tactics.Util.fst(90,28-92,12)
                          (= @x3 (Prims.Cons uu___214 @x0 @x7 @x8)))
                         (forall ((@x10 Term))
                          (! (implies
                            (and
                             (HasType @x10 (Tm_arrow_87a9556ad7722a7656e443078eabba4e uu___213 @x1))
                             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(90,22-95,31)
                             (forall ((@x11 Term))
                              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(90,22-95,31)
                               (Valid
                                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(90,22-95,31)
                                (ApplyTT @x10 @x11))
                               :pattern ((ApplyTT @x10 @x11))
                               :qid @query.12)))
                            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(93,13-93,14)
                            (forall ((@x11 Term))
                             (! (implies
                               (HasType @x11 (FStar.Pervasives.Native.option uu___213 @x1))
                               (forall ((@x12 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x12
                                    (Tm_arrow_87a9556ad7722a7656e443078eabba4e uu___213 @x1))
                                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(90,22-95,31)
                                   (forall ((@x13 Term))
                                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(90,22-95,31)
                                     (Valid
                                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(90,22-95,31)
                                      (ApplyTT @x12 @x13))
                                     :pattern ((ApplyTT @x12 @x13))
                                     :qid @query.15))
                                   ;; def=FStar.Tactics.Util.fst(93,13-93,17); use=FStar.Tactics.Util.fst(93,13-93,17)
                                   (not
                                    ;; def=FStar.Tactics.Util.fst(93,13-93,17); use=FStar.Tactics.Util.fst(93,13-93,17)
                                    (BoxBool_proj_0
                                     (FStar.Pervasives.Native.uu___is_Some uu___213 @x1 @x11)))
                                   ;; def=FStar.Tactics.Util.fst(93,13-93,17); use=FStar.Tactics.Util.fst(93,13-93,17)
                                   (not
                                    ;; def=FStar.Tactics.Util.fst(93,13-93,17); use=FStar.Tactics.Util.fst(93,13-93,17)
                                    (BoxBool_proj_0
                                     (FStar.Pervasives.Native.uu___is_None uu___213 @x1 @x11))))
                                  label_3)
                                 :qid @query.14)))
                              :qid @query.13)))
                           :qid @query.11)))
                        :qid @query.9)))
                     :qid @query.8)))
                  :qid @query.7)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.Util.tryPick, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___120 () Universe)
; universe local constant
(declare-fun uu___121 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_83a308f4e6d302292a73fcca8cb7871e (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(97,15-97,27); use=FStar.Tactics.Util.fst(97,15-97,27)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Util.fst(97,15-97,27); use=FStar.Tactics.Util.fst(97,15-97,27)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_83a308f4e6d302292a73fcca8cb7871e @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_83a308f4e6d302292a73fcca8cb7871e @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_83a308f4e6d302292a73fcca8cb7871e.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_83a308f4e6d302292a73fcca8cb7871e))
  :named non_total_function_typing_Non_total_Tm_arrow_83a308f4e6d302292a73fcca8cb7871e))
; _: option 'b -> prop
(declare-fun Tm_arrow_87a9556ad7722a7656e443078eabba4e (Universe Term) Term)
; kinding_Tm_arrow_87a9556ad7722a7656e443078eabba4e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(97,49-97,60); use=FStar.Tactics.Util.fst(98,2-100,24)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
  :named kinding_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(97,49-97,60); use=FStar.Tactics.Util.fst(98,2-100,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u2 @x3)))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
; interpretation_Tm_arrow_87a9556ad7722a7656e443078eabba4e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(97,49-97,60); use=FStar.Tactics.Util.fst(98,2-100,24)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u1 @x2))
     (and
      ;; def=FStar.Tactics.Util.fst(97,49-97,60); use=FStar.Tactics.Util.fst(98,2-100,24)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Pervasives.Native.option @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_87a9556ad7722a7656e443078eabba4e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u1 @x2)))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_87a9556ad7722a7656e443078eabba4e))

; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (f: (_: 'a -> FStar.Tactics.Effect.Tac 'b))
;   (x: FStar.Pervasives.Native.option 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Pervasives.Native.option 'b -> Prims.prop)).
;     (forall (r: FStar.Pervasives.Native.option 'b). p r) ==>
;     (forall (k: (_: FStar.Pervasives.Native.option 'b -> Prims.prop)).
;         (forall (r: FStar.Pervasives.Native.option 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(None? x) /\ ~(Some? x) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let map_opt’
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
       (HasType @x0 (Tm_type uu___120))
       (HasType @x1 (Tm_type uu___121))
       (HasType @x2 (Non_total_Tm_arrow_83a308f4e6d302292a73fcca8cb7871e @x0 @x1))
       (HasType @x3 (FStar.Pervasives.Native.option uu___120 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_arrow_87a9556ad7722a7656e443078eabba4e uu___121 @x1))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(98,2-100,24)
          (forall ((@x5 Term))
           (! (implies
             (or label_1 (HasType @x5 (FStar.Pervasives.Native.option uu___121 @x1)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(98,2-100,24)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(98,2-100,24)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(98,2-100,24)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(98,2-100,24)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Tm_arrow_87a9556ad7722a7656e443078eabba4e uu___121 @x1))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(98,2-100,24)
             (forall ((@x6 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(98,2-100,24)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(98,2-100,24)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=FStar.Tactics.Util.fst(97,30-97,31); use=FStar.Tactics.Util.fst(98,8-98,9)
             (not
              ;; def=FStar.Tactics.Util.fst(97,30-97,31); use=FStar.Tactics.Util.fst(98,8-98,9)
              (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None uu___120 @x0 @x3)))
             ;; def=FStar.Tactics.Util.fst(97,30-97,31); use=FStar.Tactics.Util.fst(98,8-98,9)
             (not
              ;; def=FStar.Tactics.Util.fst(97,30-97,31); use=FStar.Tactics.Util.fst(98,8-98,9)
              (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some uu___120 @x0 @x3))))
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

; QUERY ID: (FStar.Tactics.Util.map_opt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___378 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.repeatn (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.repeatn@tok (Universe) Term)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_51916ab8213bac370c7a55feb76ac968 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(103,18-103,45); use=FStar.Tactics.Util.fst(103,41-103,54)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Util.fst(103,18-103,45); use=FStar.Tactics.Util.fst(103,41-103,54)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_51916ab8213bac370c7a55feb76ac968 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_51916ab8213bac370c7a55feb76ac968 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_51916ab8213bac370c7a55feb76ac968.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_51916ab8213bac370c7a55feb76ac968))
  :named non_total_function_typing_Non_total_Tm_arrow_51916ab8213bac370c7a55feb76ac968))
(declare-fun Tm_refine_de2f9daca929bd06907716e811e95d32 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(104,4-106,34)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_de2f9daca929bd06907716e811e95d32 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_de2f9daca929bd06907716e811e95d32 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_de2f9daca929bd06907716e811e95d32))
  :named refinement_kinding_Tm_refine_de2f9daca929bd06907716e811e95d32))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(104,4-106,34)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_de2f9daca929bd06907716e811e95d32 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x4))
      ;; def=FStar.Tactics.Util.fst(103,72-103,94); use=FStar.Tactics.Util.fst(104,4-106,34)
      (or
       ;; def=FStar.Tactics.Util.fst(103,72-103,77); use=FStar.Tactics.Util.fst(104,4-106,34)
       (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Tactics.Util.fst(103,81-103,94); use=FStar.Tactics.Util.fst(104,4-106,34)
       (= (FStar.List.Tot.Base.length @u2 @x4 @x1) @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_de2f9daca929bd06907716e811e95d32 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_de2f9daca929bd06907716e811e95d32))
  :named refinement_interpretation_Tm_refine_de2f9daca929bd06907716e811e95d32))
; haseq for Tm_refine_de2f9daca929bd06907716e811e95d32
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(104,4-106,34)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_de2f9daca929bd06907716e811e95d32 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_de2f9daca929bd06907716e811e95d32 @u0 @x1 @x2))))
    :qid haseqTm_refine_de2f9daca929bd06907716e811e95d32))
  :named haseqTm_refine_de2f9daca929bd06907716e811e95d32))
; _: l: list a {n < 0 \/ length l == n} -> prop
(declare-fun Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391 (Universe Term Term) Term)
; kinding_Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(104,4-106,34)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391))
  :named kinding_Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(104,4-106,34)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391 @u2 @x3 @x4)))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391))
; interpretation_Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(104,4-106,34)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391 @u1 @x2 @x3))
     (and
      ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(104,4-106,34)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_de2f9daca929bd06907716e811e95d32 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391 @u1 @x2 @x3)))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391))










(declare-fun Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(106,17-106,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1))
  :named refinement_kinding_Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(106,17-106,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x4))
      ;; def=FStar.Tactics.Util.fst(103,72-103,94); use=FStar.Tactics.Util.fst(106,17-106,24)
      (or
       ;; def=FStar.Tactics.Util.fst(103,72-103,77); use=FStar.Tactics.Util.fst(106,17-106,24)
       (< (BoxInt_proj_0 (Prims.op_Subtraction @x3 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Tactics.Util.fst(103,81-103,94); use=FStar.Tactics.Util.fst(106,17-106,24)
       (= (FStar.List.Tot.Base.length @u2 @x4 @x1) (Prims.op_Subtraction @x3 (BoxInt 1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1))
  :named refinement_interpretation_Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1))
; haseq for Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(106,17-106,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1 @u0 @x1 @x2))))
    :qid haseqTm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1))
  :named haseqTm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1))
; _: l: list a {n - 1 < 0 \/ length l == n - 1} -> prop
(declare-fun Tm_arrow_803c19aa55f8cf05650167412815000d (Universe Term Term) Term)
; kinding_Tm_arrow_803c19aa55f8cf05650167412815000d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(104,4-106,34)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_803c19aa55f8cf05650167412815000d @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_803c19aa55f8cf05650167412815000d @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_803c19aa55f8cf05650167412815000d))
  :named kinding_Tm_arrow_803c19aa55f8cf05650167412815000d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(104,4-106,34)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_803c19aa55f8cf05650167412815000d @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_803c19aa55f8cf05650167412815000d @u2 @x3 @x4)))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_803c19aa55f8cf05650167412815000d))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_803c19aa55f8cf05650167412815000d))
; interpretation_Tm_arrow_803c19aa55f8cf05650167412815000d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(104,4-106,34)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_803c19aa55f8cf05650167412815000d @u1 @x2 @x3))
     (and
      ;; def=FStar.Tactics.Util.fst(103,62-103,96); use=FStar.Tactics.Util.fst(104,4-106,34)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_803c19aa55f8cf05650167412815000d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_803c19aa55f8cf05650167412815000d @u1 @x2 @x3)))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_803c19aa55f8cf05650167412815000d))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_803c19aa55f8cf05650167412815000d))











; Encoding query formula : forall (a: Type) (n: Prims.int) (t: (_: Prims.unit -> FStar.Tactics.Effect.Tac a)).
;   (* - Could not prove post-condition *)
;   forall (p: (_: l: Prims.list a {n < 0 \/ FStar.List.Tot.Base.length l == n} -> Prims.prop)).
;     (forall (r: l: Prims.list a {n < 0 \/ FStar.List.Tot.Base.length l == n}). p r) ==>
;     (forall (k: (_: l: Prims.list a {n < 0 \/ FStar.List.Tot.Base.length l == n} -> Prims.prop)).
;         (forall (r: l: Prims.list a {n < 0 \/ FStar.List.Tot.Base.length l == n}).
;             {:pattern Prims.guard_free (k r)}
;             k r) ==>
;         (forall (k: (_: l: Prims.list a {n < 0 \/ FStar.List.Tot.Base.length l == n} -> Prims.prop))
;           .
;             (forall (r: l: Prims.list a {n < 0 \/ FStar.List.Tot.Base.length l == n}).
;                 {:pattern Prims.guard_free (k r)}
;                 k r) ==>
;             (n <= 0 = true ==> n <= 0 == true ==> n < 0 \/ FStar.List.Tot.Base.length [] == n) /\
;             (~(n <= 0 = true) ==>
;               (forall (x: Prims.bool)
;                   (k:
;                   (_: l: Prims.list a {n < 0 \/ FStar.List.Tot.Base.length l == n} -> Prims.prop)).
;                   (forall (r: l: Prims.list a {n < 0 \/ FStar.List.Tot.Base.length l == n}).
;                       {:pattern Prims.guard_free (k r)}
;                       k r) ==>
;                   n <= 0 == x ==>
;                   (forall (k:
;                       (_: l: Prims.list a {n < 0 \/ FStar.List.Tot.Base.length l == n} -> Prims.prop
;                       )).
;                       (forall (r: l: Prims.list a {n < 0 \/ FStar.List.Tot.Base.length l == n}).
;                           {:pattern Prims.guard_free (k r)}
;                           k r) ==>
;                       (forall (r: a)
;                           (k:
;                           (_: l: Prims.list a {n < 0 \/ FStar.List.Tot.Base.length l == n}
;                               -> Prims.prop)).
;                           (forall (r: l: Prims.list a {n < 0 \/ FStar.List.Tot.Base.length l == n}).
;                               {:pattern Prims.guard_free (k r)}
;                               k r) ==>
;                           (forall (k:
;                               (
;                                     _:
;                                       l:
;                                       Prims.list a
;                                         {n - 1 < 0 \/ FStar.List.Tot.Base.length l == n - 1}
;                                   -> Prims.prop)).
;                               (forall (r:
;                                   l:
;                                   Prims.list a {n - 1 < 0 \/ FStar.List.Tot.Base.length l == n - 1})
;                                 .
;                                   {:pattern Prims.guard_free (k r)}
;                                   (forall (k:
;                                       (
;                                             _:
;                                               l:
;                                               Prims.list a
;                                                 {n < 0 \/ FStar.List.Tot.Base.length l == n}
;                                           -> Prims.prop)).
;                                       (forall (r:
;                                           l:
;                                           Prims.list a {n < 0 \/ FStar.List.Tot.Base.length l == n})
;                                         .
;                                           {:pattern Prims.guard_free (k r)}
;                                           k r) ==>
;                                       n < 0 \/ FStar.List.Tot.Base.length (r :: r) == n) ==>
;                                   k r) ==>
;                               (forall (r:
;                                   l:
;                                   Prims.list a {n - 1 < 0 \/ FStar.List.Tot.Base.length l == n - 1})
;                                 .
;                                   k r))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec repeatn’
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
       (HasType @x0 (Tm_type uu___378))
       (HasType @x1 Prims.int)
       (HasType @x2 (Non_total_Tm_arrow_51916ab8213bac370c7a55feb76ac968 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391 uu___378 @x1 @x0))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(104,4-106,34)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 (Tm_refine_de2f9daca929bd06907716e811e95d32 uu___378 @x1 @x0)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(104,4-106,34)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(104,4-106,34)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(104,4-106,34)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(104,4-106,34)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391 uu___378 @x1 @x0))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(104,4-106,34)
             (forall ((@x5 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4)))
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 (Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391 uu___378 @x1 @x0))
                ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(104,4-106,34)
                (forall ((@x6 Term))
                 (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
                  (Valid
                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
                   (ApplyTT @x5 @x6))
                  :pattern ((ApplyTT @x5 @x6))
                  :qid @query.6)))
               ;; def=FStar.Tactics.Effect.fsti(73,16-74,40); use=FStar.Tactics.Util.fst(104,4-106,34)
               (and
                (implies
                 ;; def=FStar.Tactics.Effect.fsti(73,16-73,36); use=FStar.Tactics.Util.fst(104,4-106,34)
                 (and
                  ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Util.fst(104,4-106,34)
                  (= (Prims.op_LessThanOrEqual @x1 (BoxInt 0)) (BoxBool true))
                  ;; def=FStar.Tactics.Util.fst(104,7-104,13); use=FStar.Tactics.Util.fst(104,7-104,13)
                  (= (Prims.op_LessThanOrEqual @x1 (BoxInt 0)) (BoxBool true)))
                 ;; def=FStar.Tactics.Util.fst(103,72-103,94); use=FStar.Tactics.Util.fst(105,9-105,11)
                 (or
                  label_2
                  ;; def=FStar.Tactics.Util.fst(103,72-103,77); use=FStar.Tactics.Util.fst(105,9-105,11)
                  (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=FStar.Tactics.Util.fst(103,81-103,94); use=FStar.Tactics.Util.fst(105,9-105,11)
                  (= (FStar.List.Tot.Base.length uu___378 @x0 (Prims.Nil uu___378 @x0)) @x1)))
                (implies
                 ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.Util.fst(104,4-106,34)
                 (not
                  ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Util.fst(104,4-106,34)
                  (= (Prims.op_LessThanOrEqual @x1 (BoxInt 0)) (BoxBool true)))
                 ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Util.fst(104,4-106,34)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 Prims.bool)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 (Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391 uu___378 @x1 @x0))
                        ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(104,4-106,34)
                        (forall ((@x8 Term))
                         (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
                          (Valid
                           ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
                           (ApplyTT @x7 @x8))
                          :pattern ((ApplyTT @x7 @x8))
                          :qid @query.9))
                        ;; def=FStar.Tactics.Util.fst(104,7-106,34); use=FStar.Tactics.Util.fst(104,7-106,34)
                        (= (Prims.op_LessThanOrEqual @x1 (BoxInt 0)) @x6))
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 (Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391 uu___378 @x1 @x0))
                           ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(104,4-106,34)
                           (forall ((@x9 Term))
                            (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
                             (Valid
                              ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
                              (ApplyTT @x8 @x9))
                             :pattern ((ApplyTT @x8 @x9))
                             :qid @query.11)))
                          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(106,9-106,10)
                          (forall ((@x9 Term))
                           (! (implies
                             (HasType @x9 @x0)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x10
                                  (Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391 uu___378 @x1 @x0))
                                 ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(104,4-106,34)
                                 (forall ((@x11 Term))
                                  (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
                                   (Valid
                                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
                                    (ApplyTT @x10 @x11))
                                   :pattern ((ApplyTT @x10 @x11))
                                   :qid @query.14)))
                                ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Util.fst(104,4-106,34)
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x11
                                     (Tm_arrow_803c19aa55f8cf05650167412815000d uu___378 @x1 @x0))
                                    ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Util.fst(104,4-106,34)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (forall ((@x13 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x13
                                            (Tm_arrow_5d1f2623bf01e5e3d19f109d8862f391
                                             uu___378
                                             @x1
                                             @x0))
                                           ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(104,4-106,34)
                                           (forall ((@x14 Term))
                                            (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
                                             (Valid
                                              ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
                                              (ApplyTT @x13 @x14))
                                             :pattern ((ApplyTT @x13 @x14))
                                             :qid @query.18)))
                                          ;; def=FStar.Tactics.Util.fst(103,72-103,94); use=FStar.Tactics.Util.fst(106,9-106,34)
                                          (or
                                           label_3
                                           ;; def=FStar.Tactics.Util.fst(103,72-103,77); use=FStar.Tactics.Util.fst(106,9-106,34)
                                           (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                                           ;; def=FStar.Tactics.Util.fst(103,81-103,94); use=FStar.Tactics.Util.fst(106,9-106,34)
                                           (=
                                            (FStar.List.Tot.Base.length
                                             uu___378
                                             @x0
                                             (Prims.Cons uu___378 @x0 @x9 @x12))
                                            @x1)))
                                         :qid @query.17))
                                       ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
                                       (Valid
                                        ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(104,4-106,34)
                                        (ApplyTT @x11 @x12)))
                                      :weight 0
                                      :pattern ((ApplyTT @x11 @x12))
                                      :qid @query.16)))
                                   ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(106,17-106,24)
                                   (forall ((@x12 Term))
                                    (! (implies
                                      (HasType
                                       @x12
                                       (Tm_refine_8d47cc57096d8dcd8a97c4ba5d46aae1 uu___378 @x1 @x0))
                                      ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.Util.fst(104,4-106,34)
                                      (Valid
                                       ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.Util.fst(104,4-106,34)
                                       (ApplyTT @x11 @x12)))
                                     :qid @query.19)))
                                  :qid @query.15)))
                               :qid @query.13)))
                            :qid @query.12)))
                         :qid @query.10)))
                      :qid @query.8)))
                   :qid @query.7)))))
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

; QUERY ID: (FStar.Tactics.Util.repeatn, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___259 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.tryFind (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.tryFind@tok (Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(108,18-108,42); use=FStar.Tactics.Util.fst(108,29-108,42)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Util.fst(108,18-108,42); use=FStar.Tactics.Util.fst(108,29-108,42)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542))
  :named non_total_function_typing_Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542))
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
 (! ;; def=FStar.Tactics.Util.fst(108,61-108,65); use=FStar.Tactics.Util.fst(109,2-113,21)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
; interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(108,61-108,65); use=FStar.Tactics.Util.fst(109,2-113,21)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
     (and
      ;; def=FStar.Tactics.Util.fst(108,61-108,65); use=FStar.Tactics.Util.fst(109,2-113,21)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.bool) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))

; Encoding query formula : forall (a: Type) (f: (_: a -> FStar.Tactics.Effect.Tac Prims.bool)) (l: Prims.list a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.bool -> Prims.prop)).
;     (forall (r: Prims.bool). p r) ==>
;     (forall (k: (_: Prims.bool -> Prims.prop)).
;         (forall (r: Prims.bool). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec tryFind’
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
       (HasType @x0 (Tm_type uu___259))
       (HasType @x1 (Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542 @x0))
       (HasType @x2 (Prims.list uu___259 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(109,2-113,21)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 Prims.bool))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(109,2-113,21)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(109,2-113,21)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(109,2-113,21)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(109,2-113,21)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(109,2-113,21)
             (forall ((@x5 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(109,2-113,21)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(109,2-113,21)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.Tactics.Util.fst(108,45-108,46); use=FStar.Tactics.Util.fst(109,8-109,9)
             (not
              ;; def=FStar.Tactics.Util.fst(108,45-108,46); use=FStar.Tactics.Util.fst(109,8-109,9)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___259 @x0 @x2)))
             ;; def=FStar.Tactics.Util.fst(108,45-108,46); use=FStar.Tactics.Util.fst(109,8-109,9)
             (not
              ;; def=FStar.Tactics.Util.fst(108,45-108,46); use=FStar.Tactics.Util.fst(109,8-109,9)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___259 @x0 @x2))))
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

; QUERY ID: (FStar.Tactics.Util.tryFind, 1)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___495 () Universe)
; universe local constant
(declare-fun uu___494 () Universe)
; universe local constant
(declare-fun uu___493 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun
 FStar.Tactics.Util.fold_left2
 (Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.fold_left2@tok (Universe Universe Universe) Term)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_15fcfb7dc0bac36aa1d7a4146d5c7adc (Term Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(115,21-115,28); use=FStar.Tactics.Util.fst(115,38-115,58)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=FStar.Tactics.Util.fst(115,21-115,28); use=FStar.Tactics.Util.fst(115,38-115,58)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and (HasType @x3 (Tm_type @u0)) (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
       (HasType
        (Non_total_Tm_arrow_15fcfb7dc0bac36aa1d7a4146d5c7adc @x3 @x4 @x5)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_15fcfb7dc0bac36aa1d7a4146d5c7adc @x3 @x4 @x5)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_15fcfb7dc0bac36aa1d7a4146d5c7adc.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_15fcfb7dc0bac36aa1d7a4146d5c7adc))
  :named non_total_function_typing_Non_total_Tm_arrow_15fcfb7dc0bac36aa1d7a4146d5c7adc))





; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (c: Type)
;   (f: (_: a -> _: b -> _: c -> FStar.Tactics.Effect.Tac a))
;   (x: a)
;   (l1: Prims.list b)
;   (l2: Prims.list c).
;   (* - Could not prove post-condition *)
;   forall (p: (_: a -> Prims.prop)).
;     FStar.List.Tot.Base.length l1 == FStar.List.Tot.Base.length l2 /\ (forall (r: a). p r) ==>
;     (forall (k: (_: a -> Prims.prop)).
;         (forall (r: a). {:pattern Prims.guard_free (k r)} p r ==> k r) ==>
;         (~(Nil? (l1, l2)._1 && Nil? (l1, l2)._2) /\ ~(Cons? (l1, l2)._1 && Cons? (l1, l2)._2) ==>
;           Prims.l_False) /\
;         (forall (k: (_: a -> Prims.prop)).
;             (forall (r: a). {:pattern Prims.guard_free (k r)} k r ==> k r) ==>
;             (Nil? (l1, l2)._1 && Nil? (l1, l2)._2 ==>
;               (l1, l2) == ([], []) ==>
;               (forall (any_result: a).
;                   any_result == x ==>
;                   (forall (return_val: a). return_val == any_result ==> k return_val))) /\
;             (~(Nil? (l1, l2)._1 && Nil? (l1, l2)._2) ==>
;               (forall (x: b) (x: Prims.list b) (x: c) (x: Prims.list c) (k: (_: a -> Prims.prop)).
;                   (forall (r: a). {:pattern Prims.guard_free (k r)} k r ==> k r) ==>
;                   (l1, l2) == (x :: x, x :: x) ==>
;                   (forall (k: (_: a -> Prims.prop)).
;                       (forall (r: a). {:pattern Prims.guard_free (k r)} k r ==> k r) ==>
;                       (forall (r: a).
;                           FStar.List.Tot.Base.length x == FStar.List.Tot.Base.length x /\
;                           (forall (r: a). k r)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_left2’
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
       (HasType @x0 (Tm_type uu___495))
       (HasType @x1 (Tm_type uu___494))
       (HasType @x2 (Tm_type uu___493))
       (HasType @x3 (Non_total_Tm_arrow_15fcfb7dc0bac36aa1d7a4146d5c7adc @x0 @x1 @x2))
       (HasType @x4 @x0)
       (HasType @x5 (Prims.list uu___494 @x1))
       (HasType @x6 (Prims.list uu___493 @x2)))
      ;; def=FStar.Tactics.Effect.fsti(90,19-90,46); use=FStar.Tactics.Util.fst(119,2-122,38)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___495))
          ;; def=FStar.Tactics.Util.fst(117,16-117,38); use=FStar.Tactics.Util.fst(119,2-122,38)
          (=
           (FStar.List.Tot.Base.length uu___494 @x1 @x5)
           (FStar.List.Tot.Base.length uu___493 @x2 @x6))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(119,2-122,38)
          (forall ((@x8 Term))
           (! (implies
             (or label_1 (HasType @x8 @x0))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(119,2-122,38)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(119,2-122,38)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(119,2-122,38)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(119,2-122,38)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Util.fst(119,2-122,38)
         (forall ((@x8 Term))
          (! (implies
            (and
             (HasType @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___495))
             ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Util.fst(119,2-122,38)
             (forall ((@x9 Term))
              (! (implies
                ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Util.fst(119,2-122,38)
                (Valid
                 ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Util.fst(119,2-122,38)
                 (ApplyTT @x7 @x9))
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(119,2-122,38)
                (Valid
                 ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(119,2-122,38)
                 (ApplyTT @x8 @x9)))
               :weight 0
               :pattern ((ApplyTT @x8 @x9))
               :qid @query.4)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.Util.fst(119,2-122,38)
            (and
             (implies
              ;; def=FStar.Tactics.Util.fst(120,4-121,22); use=FStar.Tactics.Util.fst(120,4-121,22)
              (and
               ;; def=FStar.Tactics.Util.fst(120,4-120,10); use=FStar.Tactics.Util.fst(120,4-120,10)
               (not
                ;; def=FStar.Tactics.Util.fst(120,4-120,10); use=FStar.Tactics.Util.fst(120,4-120,10)
                (and
                 (BoxBool_proj_0
                  (Prims.uu___is_Nil
                   uu___494
                   @x1
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                    uu___494
                    uu___493
                    (Prims.list uu___494 @x1)
                    (Prims.list uu___493 @x2)
                    (FStar.Pervasives.Native.Mktuple2
                     uu___494
                     uu___493
                     (Prims.list uu___494 @x1)
                     (Prims.list uu___493 @x2)
                     @x5
                     @x6))))
                 (BoxBool_proj_0
                  (Prims.uu___is_Nil
                   uu___493
                   @x2
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                    uu___494
                    uu___493
                    (Prims.list uu___494 @x1)
                    (Prims.list uu___493 @x2)
                    (FStar.Pervasives.Native.Mktuple2
                     uu___494
                     uu___493
                     (Prims.list uu___494 @x1)
                     (Prims.list uu___493 @x2)
                     @x5
                     @x6))))))
               ;; def=FStar.Tactics.Util.fst(121,4-121,22); use=FStar.Tactics.Util.fst(121,4-121,22)
               (not
                ;; def=FStar.Tactics.Util.fst(121,4-121,22); use=FStar.Tactics.Util.fst(121,4-121,22)
                (and
                 (BoxBool_proj_0
                  (Prims.uu___is_Cons
                   uu___494
                   @x1
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                    uu___494
                    uu___493
                    (Prims.list uu___494 @x1)
                    (Prims.list uu___493 @x2)
                    (FStar.Pervasives.Native.Mktuple2
                     uu___494
                     uu___493
                     (Prims.list uu___494 @x1)
                     (Prims.list uu___493 @x2)
                     @x5
                     @x6))))
                 (BoxBool_proj_0
                  (Prims.uu___is_Cons
                   uu___493
                   @x2
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                    uu___494
                    uu___493
                    (Prims.list uu___494 @x1)
                    (Prims.list uu___493 @x2)
                    (FStar.Pervasives.Native.Mktuple2
                     uu___494
                     uu___493
                     (Prims.list uu___494 @x1)
                     (Prims.list uu___493 @x2)
                     @x5
                     @x6)))))))
              label_2)
             ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Util.fst(119,2-122,38)
             (forall ((@x9 Term))
              (! (implies
                (and
                 (HasType @x9 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___495))
                 ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Util.fst(119,2-122,38)
                 (forall ((@x10 Term))
                  (! (implies
                    ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Util.fst(119,2-122,38)
                    (Valid
                     ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Util.fst(119,2-122,38)
                     (ApplyTT @x8 @x10))
                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(119,2-122,38)
                    (Valid
                     ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(119,2-122,38)
                     (ApplyTT @x9 @x10)))
                   :weight 0
                   :pattern ((ApplyTT @x9 @x10))
                   :qid @query.6)))
                ;; def=FStar.Tactics.Effect.fsti(73,16-74,40); use=FStar.Tactics.Util.fst(119,2-122,38)
                (and
                 (implies
                  ;; def=FStar.Tactics.Effect.fsti(73,16-73,36); use=FStar.Tactics.Util.fst(119,2-122,38)
                  (and
                   (BoxBool_proj_0
                    (Prims.uu___is_Nil
                     uu___494
                     @x1
                     (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                      uu___494
                      uu___493
                      (Prims.list uu___494 @x1)
                      (Prims.list uu___493 @x2)
                      (FStar.Pervasives.Native.Mktuple2
                       uu___494
                       uu___493
                       (Prims.list uu___494 @x1)
                       (Prims.list uu___493 @x2)
                       @x5
                       @x6))))
                   (BoxBool_proj_0
                    (Prims.uu___is_Nil
                     uu___493
                     @x2
                     (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                      uu___494
                      uu___493
                      (Prims.list uu___494 @x1)
                      (Prims.list uu___493 @x2)
                      (FStar.Pervasives.Native.Mktuple2
                       uu___494
                       uu___493
                       (Prims.list uu___494 @x1)
                       (Prims.list uu___493 @x2)
                       @x5
                       @x6))))
                   ;; def=FStar.Tactics.Util.fst(119,8-120,10); use=FStar.Tactics.Util.fst(119,8-120,10)
                   (=
                    (FStar.Pervasives.Native.Mktuple2
                     uu___494
                     uu___493
                     (Prims.list uu___494 @x1)
                     (Prims.list uu___493 @x2)
                     @x5
                     @x6)
                    (FStar.Pervasives.Native.Mktuple2
                     uu___494
                     uu___493
                     (Prims.list uu___494 @x1)
                     (Prims.list uu___493 @x2)
                     (Prims.Nil uu___494 @x1)
                     (Prims.Nil uu___493 @x2))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.Util.fst(119,2-122,38)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType @x10 @x0)
                      ;; def=FStar.Tactics.Util.fst(115,21-115,62); use=FStar.Tactics.Util.fst(119,2-122,38)
                      (= @x10 @x4))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.Tactics.Util.fst(119,2-122,38)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 @x0)
                         ;; def=Prims.fst(322,26-322,41); use=FStar.Tactics.Util.fst(119,2-122,38)
                         (= @x11 @x10))
                        ;; def=FStar.Tactics.Effect.fsti(134,24-134,27); use=FStar.Tactics.Util.fst(119,2-122,38)
                        (Valid
                         ;; def=FStar.Tactics.Effect.fsti(134,24-134,27); use=FStar.Tactics.Util.fst(119,2-122,38)
                         (ApplyTT @x9 @x11)))
                       :qid @query.8)))
                    :qid @query.7)))
                 (implies
                  ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.Util.fst(119,2-122,38)
                  (not
                   ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Util.fst(119,2-122,38)
                   (and
                    (BoxBool_proj_0
                     (Prims.uu___is_Nil
                      uu___494
                      @x1
                      (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                       uu___494
                       uu___493
                       (Prims.list uu___494 @x1)
                       (Prims.list uu___493 @x2)
                       (FStar.Pervasives.Native.Mktuple2
                        uu___494
                        uu___493
                        (Prims.list uu___494 @x1)
                        (Prims.list uu___493 @x2)
                        @x5
                        @x6))))
                    (BoxBool_proj_0
                     (Prims.uu___is_Nil
                      uu___493
                      @x2
                      (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                       uu___494
                       uu___493
                       (Prims.list uu___494 @x1)
                       (Prims.list uu___493 @x2)
                       (FStar.Pervasives.Native.Mktuple2
                        uu___494
                        uu___493
                        (Prims.list uu___494 @x1)
                        (Prims.list uu___493 @x2)
                        @x5
                        @x6))))))
                  ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Util.fst(119,2-122,38)
                  (forall ((@x10 Term))
                   (! (implies
                     (HasType @x10 @x1)
                     ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Util.fst(119,2-122,38)
                     (forall ((@x11 Term))
                      (! (implies
                        (HasType @x11 (Prims.list uu___494 @x1))
                        ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Util.fst(119,2-122,38)
                        (forall ((@x12 Term))
                         (! (implies
                           (HasType @x12 @x2)
                           ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Util.fst(119,2-122,38)
                           (forall ((@x13 Term))
                            (! (implies
                              (HasType @x13 (Prims.list uu___493 @x2))
                              ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Util.fst(119,2-122,38)
                              (forall ((@x14 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x14
                                   (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___495))
                                  ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Util.fst(119,2-122,38)
                                  (forall ((@x15 Term))
                                   (! (implies
                                     ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Util.fst(119,2-122,38)
                                     (Valid
                                      ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Util.fst(119,2-122,38)
                                      (ApplyTT @x9 @x15))
                                     ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(119,2-122,38)
                                     (Valid
                                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(119,2-122,38)
                                      (ApplyTT @x14 @x15)))
                                    :weight 0
                                    :pattern ((ApplyTT @x14 @x15))
                                    :qid @query.14))
                                  ;; def=FStar.Tactics.Util.fst(119,8-121,22); use=FStar.Tactics.Util.fst(119,8-121,22)
                                  (=
                                   (FStar.Pervasives.Native.Mktuple2
                                    uu___494
                                    uu___493
                                    (Prims.list uu___494 @x1)
                                    (Prims.list uu___493 @x2)
                                    @x5
                                    @x6)
                                   (FStar.Pervasives.Native.Mktuple2
                                    uu___494
                                    uu___493
                                    (Prims.list uu___494 @x1)
                                    (Prims.list uu___493 @x2)
                                    (Prims.Cons uu___494 @x1 @x10 @x11)
                                    (Prims.Cons uu___493 @x2 @x12 @x13))))
                                 ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Util.fst(119,2-122,38)
                                 (forall ((@x15 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x15
                                      (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___495))
                                     ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Util.fst(119,2-122,38)
                                     (forall ((@x16 Term))
                                      (! (implies
                                        ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Util.fst(119,2-122,38)
                                        (Valid
                                         ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Util.fst(119,2-122,38)
                                         (ApplyTT @x14 @x16))
                                        ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(119,2-122,38)
                                        (Valid
                                         ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(119,2-122,38)
                                         (ApplyTT @x15 @x16)))
                                       :weight 0
                                       :pattern ((ApplyTT @x15 @x16))
                                       :qid @query.16)))
                                    ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(122,18-122,19)
                                    (forall ((@x16 Term))
                                     (! (implies
                                       (HasType @x16 @x0)
                                       ;; def=FStar.Tactics.Effect.fsti(117,24-117,61); use=FStar.Tactics.Util.fst(122,4-122,14)
                                       (and
                                        ;; def=FStar.Tactics.Util.fst(117,16-117,38); use=FStar.Tactics.Util.fst(122,4-122,14)
                                        (or
                                         label_3
                                         ;; def=FStar.Tactics.Util.fst(117,16-117,38); use=FStar.Tactics.Util.fst(122,4-122,14)
                                         (=
                                          (FStar.List.Tot.Base.length uu___494 @x1 @x11)
                                          (FStar.List.Tot.Base.length uu___493 @x2 @x13)))
                                        ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(122,4-122,14)
                                        (forall ((@x17 Term))
                                         (! (implies
                                           (HasType @x17 @x0)
                                           ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(122,4-122,14)
                                           (Valid
                                            ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(122,4-122,14)
                                            (ApplyTT @x15 @x17)))
                                          :qid @query.18))))
                                      :qid @query.17)))
                                   :qid @query.15)))
                                :qid @query.13)))
                             :qid @query.12)))
                          :qid @query.11)))
                       :qid @query.10)))
                    :qid @query.9)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.Util.fold_left2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.string () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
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
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
(push) ;; push{1
; universe local constant
(declare-fun uu___290 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.string_of_list (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.string_of_list@tok (Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(124,24-124,46); use=FStar.Tactics.Util.fst(124,31-124,46)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Util.fst(124,24-124,46); use=FStar.Tactics.Util.fst(124,31-124,46)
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
 (! ;; def=FStar.Tactics.Util.fst(124,67-124,73); use=FStar.Tactics.Util.fst(125,2-127,44)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
; interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(124,67-124,73); use=FStar.Tactics.Util.fst(125,2-127,44)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
     (and
      ;; def=FStar.Tactics.Util.fst(124,67-124,73); use=FStar.Tactics.Util.fst(125,2-127,44)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.string) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))

; Encoding query formula : forall (a: Type) (f: (_: a -> FStar.Tactics.Effect.Tac Prims.string)) (l: Prims.list a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.string -> Prims.prop)).
;     (forall (r: Prims.string). p r) ==>
;     (forall (k: (_: Prims.string -> Prims.prop)).
;         (forall (r: Prims.string). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec string_of_list’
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
       (HasType @x0 (Tm_type uu___290))
       (HasType @x1 (Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 @x0))
       (HasType @x2 (Prims.list uu___290 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(125,2-127,44)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 Prims.string))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(125,2-127,44)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(125,2-127,44)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(125,2-127,44)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(125,2-127,44)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(125,2-127,44)
             (forall ((@x5 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(125,2-127,44)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(125,2-127,44)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.Tactics.Util.fst(124,49-124,50); use=FStar.Tactics.Util.fst(125,8-125,9)
             (not
              ;; def=FStar.Tactics.Util.fst(124,49-124,50); use=FStar.Tactics.Util.fst(125,8-125,9)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___290 @x0 @x2)))
             ;; def=FStar.Tactics.Util.fst(124,49-124,50); use=FStar.Tactics.Util.fst(125,8-125,9)
             (not
              ;; def=FStar.Tactics.Util.fst(124,49-124,50); use=FStar.Tactics.Util.fst(125,8-125,9)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___290 @x0 @x2))))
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

; QUERY ID: (FStar.Tactics.Util.string_of_list, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___120 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(129,22-129,44); use=FStar.Tactics.Util.fst(129,29-129,44)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Util.fst(129,22-129,44); use=FStar.Tactics.Util.fst(129,29-129,44)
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
 (! ;; def=FStar.Tactics.Util.fst(129,67-129,73); use=FStar.Tactics.Util.fst(130,2-132,18)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
; interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(129,67-129,73); use=FStar.Tactics.Util.fst(130,2-132,18)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
     (and
      ;; def=FStar.Tactics.Util.fst(129,67-129,73); use=FStar.Tactics.Util.fst(130,2-132,18)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.string) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))

; Encoding query formula : forall (a: Type)
;   (f: (_: a -> FStar.Tactics.Effect.Tac Prims.string))
;   (o: FStar.Pervasives.Native.option a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.string -> Prims.prop)).
;     (forall (r: Prims.string). p r) ==>
;     (forall (k: (_: Prims.string -> Prims.prop)).
;         (forall (r: Prims.string). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Some? o) /\ ~(None? o) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let string_of_option’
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
       (HasType @x0 (Tm_type uu___120))
       (HasType @x1 (Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 @x0))
       (HasType @x2 (FStar.Pervasives.Native.option uu___120 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(130,2-132,18)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 Prims.string))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(130,2-132,18)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(130,2-132,18)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(130,2-132,18)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(130,2-132,18)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(130,2-132,18)
             (forall ((@x5 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(130,2-132,18)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(130,2-132,18)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.Tactics.Util.fst(129,47-129,48); use=FStar.Tactics.Util.fst(130,8-130,9)
             (not
              ;; def=FStar.Tactics.Util.fst(129,47-129,48); use=FStar.Tactics.Util.fst(130,8-130,9)
              (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some uu___120 @x0 @x2)))
             ;; def=FStar.Tactics.Util.fst(129,47-129,48); use=FStar.Tactics.Util.fst(130,8-130,9)
             (not
              ;; def=FStar.Tactics.Util.fst(129,47-129,48); use=FStar.Tactics.Util.fst(130,8-130,9)
              (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None uu___120 @x0 @x2))))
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

; QUERY ID: (FStar.Tactics.Util.string_of_option, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___185 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.Util.existsb (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.Util.existsb@tok (Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(134,25-135,17); use=FStar.Tactics.Util.fst(135,8-135,17)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Util.fst(134,25-135,17); use=FStar.Tactics.Util.fst(135,8-135,17)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542))
  :named non_total_function_typing_Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542))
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
 (! ;; def=FStar.Tactics.Util.fst(134,49-134,53); use=FStar.Tactics.Util.fst(135,22-139,21)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
    :qid FStar.Tactics.Util_pre_typing_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
  :named FStar.Tactics.Util_pre_typing_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
; interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Util.fst(134,49-134,53); use=FStar.Tactics.Util.fst(135,22-139,21)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
     (and
      ;; def=FStar.Tactics.Util.fst(134,49-134,53); use=FStar.Tactics.Util.fst(135,22-139,21)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.bool) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.Util_interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
    :qid FStar.Tactics.Util_interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))
  :named FStar.Tactics.Util_interpretation_Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2))

; Encoding query formula : forall ('a: Type) (f: (_: 'a -> FStar.Tactics.Effect.Tac Prims.bool)) (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.bool -> Prims.prop)).
;     (forall (r: Prims.bool). p r) ==>
;     (forall (k: (_: Prims.bool -> Prims.prop)).
;         (forall (r: Prims.bool). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec existsb’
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
       (HasType @x0 (Tm_type uu___185))
       (HasType @x1 (Non_total_Tm_arrow_86d7dc0798f77d0d2bd829b88358f542 @x0))
       (HasType @x2 (Prims.list uu___185 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Util.fst(135,22-139,21)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 Prims.bool))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(135,22-139,21)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(135,22-139,21)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(135,22-139,21)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Util.fst(135,22-139,21)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Tm_arrow_240a7c9dc4b7cf6b9ead456d391e92e2)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Util.fst(135,22-139,21)
             (forall ((@x5 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(135,22-139,21)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Util.fst(135,22-139,21)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.Tactics.Util.fst(135,18-135,19); use=FStar.Tactics.Util.fst(135,28-135,29)
             (not
              ;; def=FStar.Tactics.Util.fst(135,18-135,19); use=FStar.Tactics.Util.fst(135,28-135,29)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___185 @x0 @x2)))
             ;; def=FStar.Tactics.Util.fst(135,18-135,19); use=FStar.Tactics.Util.fst(135,28-135,29)
             (not
              ;; def=FStar.Tactics.Util.fst(135,18-135,19); use=FStar.Tactics.Util.fst(135,28-135,29)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___185 @x0 @x2))))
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

; QUERY ID: (FStar.Tactics.Util.existsb, 1)
; STATUS: unsat
