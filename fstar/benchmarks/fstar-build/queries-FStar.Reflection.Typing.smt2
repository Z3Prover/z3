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
(declare-fun Prims.l_True () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_556b4cb22878ea0327548dbe495c44ac (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; haseq for Tm_refine_556b4cb22878ea0327548dbe495c44ac
;;; Fact-ids: Name FStar.Order.compare_list; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Order.fst(72,6-72,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u0 @x1 @x2))))
    :qid haseqTm_refine_556b4cb22878ea0327548dbe495c44ac))
  :named haseqTm_refine_556b4cb22878ea0327548dbe495c44ac))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name FStar.Order.compare_list; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Order.fst(72,6-72,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(72,10-72,17)
      (Valid
       ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(72,10-72,17)
       (Prims.precedes @u2 @u2 @x3 (Prims.list @u2 @x3) @x1 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_556b4cb22878ea0327548dbe495c44ac))
  :named refinement_interpretation_Tm_refine_556b4cb22878ea0327548dbe495c44ac))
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
;;; Fact-ids: Name FStar.Order.compare_list; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Order.fst(72,6-72,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_556b4cb22878ea0327548dbe495c44ac))
  :named refinement_kinding_Tm_refine_556b4cb22878ea0327548dbe495c44ac))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
(declare-fun uu___271 () Universe)
; universe local constant
(declare-fun uu___270 () Universe)
; a : Type (Type)
(declare-fun x_b649f74a9eb3f9f760a2a847da1ad839_2 () Term)
; binder_x_b649f74a9eb3f9f760a2a847da1ad839_2
;;; Fact-ids: 
(assert
 (! (HasType x_b649f74a9eb3f9f760a2a847da1ad839_2 (Tm_type uu___271))
  :named binder_x_b649f74a9eb3f9f760a2a847da1ad839_2))
; b : Type (Type)
(declare-fun x_99f39908b5db6d10223bbaaeb0e73561_3 () Term)
; binder_x_99f39908b5db6d10223bbaaeb0e73561_3
;;; Fact-ids: 
(assert
 (! (HasType x_99f39908b5db6d10223bbaaeb0e73561_3 (Tm_type uu___270))
  :named binder_x_99f39908b5db6d10223bbaaeb0e73561_3))
; acc : a (a)
(declare-fun x_b8503efdc3a1beca30e560126ad5fa1c_4 () Term)
; binder_x_b8503efdc3a1beca30e560126ad5fa1c_4
;;; Fact-ids: 
(assert
 (! (HasType x_b8503efdc3a1beca30e560126ad5fa1c_4 x_b649f74a9eb3f9f760a2a847da1ad839_2)
  :named binder_x_b8503efdc3a1beca30e560126ad5fa1c_4))
; l : Prims.list b (Prims.list b)
(declare-fun x_f7ed4f943996106b23df77aa11b0219d_5 () Term)
; binder_x_f7ed4f943996106b23df77aa11b0219d_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_f7ed4f943996106b23df77aa11b0219d_5
   (Prims.list uu___270 x_99f39908b5db6d10223bbaaeb0e73561_3))
  :named binder_x_f7ed4f943996106b23df77aa11b0219d_5))
; f : _: a -> x: b{x << l} -> a (_: a -> x: b{x << l} -> a)
(declare-fun x_e203e4afc1d6ea43c2ee5ca2583ee2d1_6 () Term)
(declare-fun Tm_refine_34715e272ddbdc809f1224596d63cf27 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(44,12-44,25); use=FStar.Reflection.Typing.fsti(44,12-44,25)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_34715e272ddbdc809f1224596d63cf27 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_34715e272ddbdc809f1224596d63cf27 @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_34715e272ddbdc809f1224596d63cf27))
  :named refinement_kinding_Tm_refine_34715e272ddbdc809f1224596d63cf27))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(44,12-44,25); use=FStar.Reflection.Typing.fsti(44,12-44,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_34715e272ddbdc809f1224596d63cf27 @u2))
     (and
      (HasTypeFuel @u0 @x1 x_99f39908b5db6d10223bbaaeb0e73561_3)
      ;; def=FStar.Reflection.Typing.fsti(44,17-44,23); use=FStar.Reflection.Typing.fsti(44,17-44,23)
      (Valid
       ;; def=FStar.Reflection.Typing.fsti(44,17-44,23); use=FStar.Reflection.Typing.fsti(44,17-44,23)
       (Prims.precedes
        @u2
        @u2
        x_99f39908b5db6d10223bbaaeb0e73561_3
        (Prims.list @u2 x_99f39908b5db6d10223bbaaeb0e73561_3)
        @x1
        x_f7ed4f943996106b23df77aa11b0219d_5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_34715e272ddbdc809f1224596d63cf27 @u2)))
    :qid refinement_interpretation_Tm_refine_34715e272ddbdc809f1224596d63cf27))
  :named refinement_interpretation_Tm_refine_34715e272ddbdc809f1224596d63cf27))
; haseq for Tm_refine_34715e272ddbdc809f1224596d63cf27
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(44,12-44,25); use=FStar.Reflection.Typing.fsti(44,12-44,25)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_34715e272ddbdc809f1224596d63cf27 @u0)))
     (Valid (Prims.hasEq @u0 x_99f39908b5db6d10223bbaaeb0e73561_3)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_34715e272ddbdc809f1224596d63cf27 @u0))))
    :qid haseqTm_refine_34715e272ddbdc809f1224596d63cf27))
  :named haseqTm_refine_34715e272ddbdc809f1224596d63cf27))
; _: a -> x: b{x << l} -> a
(declare-fun Tm_arrow_45222f5634873ee2d232de8938622940 (Universe Universe) Term)
; kinding_Tm_arrow_45222f5634873ee2d232de8938622940
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(41,23-44,25); use=FStar.Reflection.Typing.fsti(44,7-44,30)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_45222f5634873ee2d232de8938622940 @u0 @u1) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_45222f5634873ee2d232de8938622940 @u0 @u1) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_45222f5634873ee2d232de8938622940))
  :named kinding_Tm_arrow_45222f5634873ee2d232de8938622940))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(41,23-44,25); use=FStar.Reflection.Typing.fsti(44,7-44,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_45222f5634873ee2d232de8938622940 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_45222f5634873ee2d232de8938622940 @u2 @u3)))
    :qid FStar.Reflection.Typing_pre_typing_Tm_arrow_45222f5634873ee2d232de8938622940))
  :named FStar.Reflection.Typing_pre_typing_Tm_arrow_45222f5634873ee2d232de8938622940))
; interpretation_Tm_arrow_45222f5634873ee2d232de8938622940
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(41,23-44,25); use=FStar.Reflection.Typing.fsti(44,7-44,30)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_45222f5634873ee2d232de8938622940 @u1 @u2))
     (and
      ;; def=FStar.Reflection.Typing.fsti(41,23-44,25); use=FStar.Reflection.Typing.fsti(44,7-44,30)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 x_b649f74a9eb3f9f760a2a847da1ad839_2)
          (HasType @x4 (Tm_refine_34715e272ddbdc809f1224596d63cf27 @u1)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) x_b649f74a9eb3f9f760a2a847da1ad839_2))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_45222f5634873ee2d232de8938622940.1))
      (IsTotFun @x0)
      ;; def=FStar.Reflection.Typing.fsti(41,23-44,25); use=FStar.Reflection.Typing.fsti(44,7-44,30)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 x_b649f74a9eb3f9f760a2a847da1ad839_2) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_45222f5634873ee2d232de8938622940.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_45222f5634873ee2d232de8938622940 @u1 @u2)))
    :qid FStar.Reflection.Typing_interpretation_Tm_arrow_45222f5634873ee2d232de8938622940))
  :named FStar.Reflection.Typing_interpretation_Tm_arrow_45222f5634873ee2d232de8938622940))
; binder_x_e203e4afc1d6ea43c2ee5ca2583ee2d1_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_e203e4afc1d6ea43c2ee5ca2583ee2d1_6
   (Tm_arrow_45222f5634873ee2d232de8938622940 uu___270 uu___271))
  :named binder_x_e203e4afc1d6ea43c2ee5ca2583ee2d1_6))

; _: a -> x: b{x << l} -> a
(declare-fun Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c (Term Universe Term Term Universe) Term)
; kinding_Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(41,23-44,25); use=FStar.Reflection.Typing.fsti(44,7-44,30)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (HasType
     (Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c @x0 @u1 @x2 @x3 @u4)
     (Tm_type (U_max @u1 @u4)))
    :pattern
     ((HasType
       (Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c @x0 @u1 @x2 @x3 @u4)
       (Tm_type (U_max @u1 @u4))))
    :qid kinding_Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c))
  :named kinding_Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(41,23-44,25); use=FStar.Reflection.Typing.fsti(44,7-44,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c @x2 @u3 @x4 @x5 @u6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c @x2 @u3 @x4 @x5 @u6)))
    :qid FStar.Reflection.Typing_pre_typing_Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c))
  :named FStar.Reflection.Typing_pre_typing_Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c))
; interpretation_Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(41,23-44,25); use=FStar.Reflection.Typing.fsti(44,7-44,30)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c @x1 @u2 @x3 @x4 @u5))
     (and
      ;; def=FStar.Reflection.Typing.fsti(41,23-44,25); use=FStar.Reflection.Typing.fsti(44,7-44,30)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 @x1)
          (HasType @x7 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x6) @x7) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c.1))
      (IsTotFun @x0)
      ;; def=FStar.Reflection.Typing.fsti(41,23-44,25); use=FStar.Reflection.Typing.fsti(44,7-44,30)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 @x1) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c @x1 @u2 @x3 @x4 @u5)))
    :qid FStar.Reflection.Typing_interpretation_Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c))
  :named FStar.Reflection.Typing_interpretation_Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c))
(declare-fun Tm_refine_40ee1428b3324ec143f10c149430c45f (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(44,3-49,41); use=FStar.Reflection.Typing.fsti(44,3-49,41)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_40ee1428b3324ec143f10c149430c45f @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_40ee1428b3324ec143f10c149430c45f @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_40ee1428b3324ec143f10c149430c45f))
  :named refinement_kinding_Tm_refine_40ee1428b3324ec143f10c149430c45f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(44,3-49,41); use=FStar.Reflection.Typing.fsti(44,3-49,41)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_40ee1428b3324ec143f10c149430c45f @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c @x6 @u2 @x4 @x5 @u3))
      ;; def=FStar.Reflection.Typing.fsti(47,2-49,41); use=FStar.Reflection.Typing.fsti(47,2-49,41)
      ;; def=FStar.Reflection.Typing.fsti(47,2-49,41); use=FStar.Reflection.Typing.fsti(47,2-49,41)
      (Valid
       ;; def=FStar.Reflection.Typing.fsti(47,2-49,41); use=FStar.Reflection.Typing.fsti(47,2-49,41)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x4)
        (Prims.list @u2 x_99f39908b5db6d10223bbaaeb0e73561_3)
        @x5
        x_f7ed4f943996106b23df77aa11b0219d_5))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_40ee1428b3324ec143f10c149430c45f @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_40ee1428b3324ec143f10c149430c45f))
  :named refinement_interpretation_Tm_refine_40ee1428b3324ec143f10c149430c45f))
; haseq for Tm_refine_40ee1428b3324ec143f10c149430c45f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(44,3-49,41); use=FStar.Reflection.Typing.fsti(44,3-49,41)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_40ee1428b3324ec143f10c149430c45f @u0 @u1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_arrow_fdb2057f1aed42a403b4bde22a28b10c @x4 @u0 @x2 @x3 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_40ee1428b3324ec143f10c149430c45f @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_40ee1428b3324ec143f10c149430c45f))
  :named haseqTm_refine_40ee1428b3324ec143f10c149430c45f))
(declare-fun FStar.Reflection.Typing.fold_left_dec (Universe Universe Term Term Term Term Term) Term)



; acc: a -> l: list b -> f: (_: a -> x: b{x << l} -> a){l << l} -> Tot a
(declare-fun Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3 (Universe Universe) Term)
; kinding_Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(41,23-49,41); use=FStar.Reflection.Typing.fsti(41,23-49,41)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3))
  :named kinding_Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(41,23-49,41); use=FStar.Reflection.Typing.fsti(41,23-49,41)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3 @u2 @u3)))
    :qid FStar.Reflection.Typing_pre_typing_Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3))
  :named FStar.Reflection.Typing_pre_typing_Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3))
; interpretation_Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(41,23-49,41); use=FStar.Reflection.Typing.fsti(41,23-49,41)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3 @u1 @u2))
     (and
      ;; def=FStar.Reflection.Typing.fsti(41,23-49,41); use=FStar.Reflection.Typing.fsti(41,23-49,41)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 @x3)
          (HasType @x6 (Prims.list @u2 @x4))
          (HasType @x7 (Tm_refine_40ee1428b3324ec143f10c149430c45f @u2 @u1 @x4 @x6 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x3))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3.1))
      (IsTotFun @x0)
      ;; def=FStar.Reflection.Typing.fsti(41,23-49,41); use=FStar.Reflection.Typing.fsti(41,23-49,41)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3.2))
      ;; def=FStar.Reflection.Typing.fsti(41,23-49,41); use=FStar.Reflection.Typing.fsti(41,23-49,41)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3.3))
      ;; def=FStar.Reflection.Typing.fsti(41,23-49,41); use=FStar.Reflection.Typing.fsti(41,23-49,41)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)) (HasType @x5 @x3))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3.4))
      ;; def=FStar.Reflection.Typing.fsti(41,23-49,41); use=FStar.Reflection.Typing.fsti(41,23-49,41)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 @x3)
          (HasType @x6 (Prims.list @u2 @x4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3 @u1 @u2)))
    :qid FStar.Reflection.Typing_interpretation_Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3))
  :named FStar.Reflection.Typing_interpretation_Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3))
(declare-fun FStar.Reflection.Typing.fold_left_dec@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(41,8-41,21); use=FStar.Reflection.Typing.fsti(41,8-41,21)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Reflection.Typing.fsti(41,8-41,21); use=FStar.Reflection.Typing.fsti(41,8-41,21)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Reflection.Typing.fold_left_dec@tok @u0 @u1) @x2) @x3)
          @x4)
         @x5)
        @x6)
       (FStar.Reflection.Typing.fold_left_dec @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Reflection.Typing.fold_left_dec@tok @u0 @u1) @x2) @x3)
           @x4)
          @x5)
         @x6))
      :pattern ((FStar.Reflection.Typing.fold_left_dec @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_FStar.Reflection.Typing.fold_left_dec.1))
    :pattern ((FStar.Reflection.Typing.fold_left_dec@tok @u0 @u1))
    :qid token_correspondence_FStar.Reflection.Typing.fold_left_dec))
  :named token_correspondence_FStar.Reflection.Typing.fold_left_dec))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(41,8-41,21); use=FStar.Reflection.Typing.fsti(41,8-41,21)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Reflection.Typing.fold_left_dec@tok @u0 @u1)
     (Tm_arrow_4709e2c2ba31914a29a17b5a92c02cf3 @u0 @u1))
    :pattern ((FStar.Reflection.Typing.fold_left_dec@tok @u0 @u1))
    :qid function_token_typing_FStar.Reflection.Typing.fold_left_dec))
  :named function_token_typing_FStar.Reflection.Typing.fold_left_dec))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(41,8-41,21); use=FStar.Reflection.Typing.fsti(41,8-41,21)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 @x2)
      (HasType @x5 (Prims.list @u1 @x3))
      (HasType @x6 (Tm_refine_40ee1428b3324ec143f10c149430c45f @u1 @u0 @x3 @x5 @x2)))
     (HasType (FStar.Reflection.Typing.fold_left_dec @u0 @u1 @x2 @x3 @x4 @x5 @x6) @x2))
    :pattern ((FStar.Reflection.Typing.fold_left_dec @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Reflection.Typing.fold_left_dec))
  :named typing_FStar.Reflection.Typing.fold_left_dec))
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post a).
;   (forall (x: a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: b) (b: Prims.list b).
;         l == b :: b ==>
;         b << l /\
;         (forall (any_result: b).
;             b == any_result ==>
;             (forall (any_result: a).
;                 f acc b == any_result ==> (forall (_: a) (x: b). x << b ==> x << l) /\ b << l))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_left_dec’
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
       (HasType @x0 (Prims.pure_post uu___271 x_b649f74a9eb3f9f760a2a847da1ad839_2))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Reflection.Typing.fsti(47,2-49,41)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Reflection.Typing.fsti(47,2-49,41)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Reflection.Typing.fsti(47,2-49,41)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Reflection.Typing.fsti(47,2-49,41)
      (and
       (implies
        ;; def=FStar.Reflection.Typing.fsti(43,3-43,4); use=FStar.Reflection.Typing.fsti(47,8-47,9)
        (and
         ;; def=FStar.Reflection.Typing.fsti(43,3-43,4); use=FStar.Reflection.Typing.fsti(47,8-47,9)
         (not
          ;; def=FStar.Reflection.Typing.fsti(43,3-43,4); use=FStar.Reflection.Typing.fsti(47,8-47,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___270
            x_99f39908b5db6d10223bbaaeb0e73561_3
            x_f7ed4f943996106b23df77aa11b0219d_5)))
         ;; def=FStar.Reflection.Typing.fsti(43,3-43,4); use=FStar.Reflection.Typing.fsti(47,8-47,9)
         (not
          ;; def=FStar.Reflection.Typing.fsti(43,3-43,4); use=FStar.Reflection.Typing.fsti(47,8-47,9)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___270
            x_99f39908b5db6d10223bbaaeb0e73561_3
            x_f7ed4f943996106b23df77aa11b0219d_5))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.Reflection.Typing.fsti(47,2-49,41)
        (not
         ;; def=FStar.Reflection.Typing.fsti(43,3-43,4); use=FStar.Reflection.Typing.fsti(47,8-47,9)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___270
           x_99f39908b5db6d10223bbaaeb0e73561_3
           x_f7ed4f943996106b23df77aa11b0219d_5)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.Reflection.Typing.fsti(47,2-49,41)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_99f39908b5db6d10223bbaaeb0e73561_3)
           ;; def=Prims.fst(381,28-381,49); use=FStar.Reflection.Typing.fsti(47,2-49,41)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___270 x_99f39908b5db6d10223bbaaeb0e73561_3))
               ;; def=FStar.Reflection.Typing.fsti(43,3-49,9); use=FStar.Reflection.Typing.fsti(47,8-49,9)
               (=
                x_f7ed4f943996106b23df77aa11b0219d_5
                (Prims.Cons uu___270 x_99f39908b5db6d10223bbaaeb0e73561_3 @x1 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Reflection.Typing.fsti(47,2-49,41)
              (and
               ;; def=FStar.Reflection.Typing.fsti(44,17-44,23); use=FStar.Reflection.Typing.fsti(49,34-49,35)
               (or
                label_2
                ;; def=FStar.Reflection.Typing.fsti(44,17-44,23); use=FStar.Reflection.Typing.fsti(49,34-49,35)
                (Valid
                 ;; def=FStar.Reflection.Typing.fsti(44,17-44,23); use=FStar.Reflection.Typing.fsti(49,34-49,35)
                 (Prims.precedes
                  uu___270
                  uu___270
                  x_99f39908b5db6d10223bbaaeb0e73561_3
                  (Prims.list uu___270 x_99f39908b5db6d10223bbaaeb0e73561_3)
                  @x1
                  x_f7ed4f943996106b23df77aa11b0219d_5)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Reflection.Typing.fsti(47,2-49,41)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 x_99f39908b5db6d10223bbaaeb0e73561_3)
                   ;; def=FStar.Reflection.Typing.fsti(44,13-49,5); use=FStar.Reflection.Typing.fsti(47,2-49,41)
                   (= @x1 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Reflection.Typing.fsti(47,2-49,41)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 x_b649f74a9eb3f9f760a2a847da1ad839_2)
                      ;; def=FStar.Reflection.Typing.fsti(42,3-49,36); use=FStar.Reflection.Typing.fsti(47,2-49,41)
                      (=
                       (ApplyTT
                        (ApplyTT
                         x_e203e4afc1d6ea43c2ee5ca2583ee2d1_6
                         x_b8503efdc3a1beca30e560126ad5fa1c_4)
                        @x1)
                       @x4))
                     ;; def=FStar.Reflection.Typing.fsti(47,2-49,41); use=FStar.Reflection.Typing.fsti(49,40-49,41)
                     (and
                      ;; def=FStar.Reflection.Typing.fsti(49,40-49,41); use=FStar.Reflection.Typing.fsti(49,40-49,41)
                      (forall ((@x5 Term) (@x6 Term))
                       (! (implies
                         (and
                          (HasType @x5 x_b649f74a9eb3f9f760a2a847da1ad839_2)
                          (HasType @x6 x_99f39908b5db6d10223bbaaeb0e73561_3)
                          ;; def=FStar.Reflection.Typing.fsti(44,17-44,23); use=FStar.Reflection.Typing.fsti(49,40-49,41)
                          (Valid
                           ;; def=FStar.Reflection.Typing.fsti(44,17-44,23); use=FStar.Reflection.Typing.fsti(49,40-49,41)
                           (Prims.precedes
                            uu___270
                            uu___270
                            x_99f39908b5db6d10223bbaaeb0e73561_3
                            (Prims.list uu___270 x_99f39908b5db6d10223bbaaeb0e73561_3)
                            @x6
                            @x2)))
                         ;; def=FStar.Reflection.Typing.fsti(44,17-44,23); use=FStar.Reflection.Typing.fsti(49,40-49,41)
                         (or
                          label_3
                          ;; def=FStar.Reflection.Typing.fsti(44,17-44,23); use=FStar.Reflection.Typing.fsti(49,40-49,41)
                          (Valid
                           ;; def=FStar.Reflection.Typing.fsti(44,17-44,23); use=FStar.Reflection.Typing.fsti(49,40-49,41)
                           (Prims.precedes
                            uu___270
                            uu___270
                            x_99f39908b5db6d10223bbaaeb0e73561_3
                            (Prims.list uu___270 x_99f39908b5db6d10223bbaaeb0e73561_3)
                            @x6
                            x_f7ed4f943996106b23df77aa11b0219d_5))))
                        :qid @query.6))
                      ;; def=FStar.Reflection.Typing.fsti(47,2-49,41); use=FStar.Reflection.Typing.fsti(49,40-49,41)
                      (or
                       label_4
                       ;; def=FStar.Reflection.Typing.fsti(47,2-49,41); use=FStar.Reflection.Typing.fsti(49,40-49,41)
                       (Valid
                        ;; def=FStar.Reflection.Typing.fsti(47,2-49,41); use=FStar.Reflection.Typing.fsti(49,40-49,41)
                        (Prims.precedes
                         uu___270
                         uu___270
                         (Prims.list uu___270 x_99f39908b5db6d10223bbaaeb0e73561_3)
                         (Prims.list uu___270 x_99f39908b5db6d10223bbaaeb0e73561_3)
                         @x2
                         x_f7ed4f943996106b23df77aa11b0219d_5)))))
                    :qid @query.5)))
                 :qid @query.4))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Reflection.Typing.fold_left_dec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___255 () Universe)
; universe local constant
(declare-fun uu___254 () Universe)
; a : Type (Type)
(declare-fun x_991332e563914b27b2e9740bc30ff74b_2 () Term)
; binder_x_991332e563914b27b2e9740bc30ff74b_2
;;; Fact-ids: 
(assert
 (! (HasType x_991332e563914b27b2e9740bc30ff74b_2 (Tm_type uu___255))
  :named binder_x_991332e563914b27b2e9740bc30ff74b_2))
; b : Type (Type)
(declare-fun x_52cfac2fe2347f0fedf7d4af21ffcb3a_3 () Term)
; binder_x_52cfac2fe2347f0fedf7d4af21ffcb3a_3
;;; Fact-ids: 
(assert
 (! (HasType x_52cfac2fe2347f0fedf7d4af21ffcb3a_3 (Tm_type uu___254))
  :named binder_x_52cfac2fe2347f0fedf7d4af21ffcb3a_3))
; l : Prims.list a (Prims.list a)
(declare-fun x_b2f7b1de20a146759bb5488cf90b0df8_4 () Term)
; binder_x_b2f7b1de20a146759bb5488cf90b0df8_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_b2f7b1de20a146759bb5488cf90b0df8_4
   (Prims.list uu___255 x_991332e563914b27b2e9740bc30ff74b_2))
  :named binder_x_b2f7b1de20a146759bb5488cf90b0df8_4))
; f : x: a{x << l} -> b (x: a{x << l} -> b)
(declare-fun x_dab697217ddd1d21f42845bf0868bc5e_5 () Term)
(declare-fun Tm_refine_766db2acf15bb0266ee3c14cf00b06dc (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(53,7-53,20); use=FStar.Reflection.Typing.fsti(53,7-53,20)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_766db2acf15bb0266ee3c14cf00b06dc @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_766db2acf15bb0266ee3c14cf00b06dc @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_766db2acf15bb0266ee3c14cf00b06dc))
  :named refinement_kinding_Tm_refine_766db2acf15bb0266ee3c14cf00b06dc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(53,7-53,20); use=FStar.Reflection.Typing.fsti(53,7-53,20)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_766db2acf15bb0266ee3c14cf00b06dc @u2))
     (and
      (HasTypeFuel @u0 @x1 x_991332e563914b27b2e9740bc30ff74b_2)
      ;; def=FStar.Reflection.Typing.fsti(53,12-53,18); use=FStar.Reflection.Typing.fsti(53,12-53,18)
      (Valid
       ;; def=FStar.Reflection.Typing.fsti(53,12-53,18); use=FStar.Reflection.Typing.fsti(53,12-53,18)
       (Prims.precedes
        @u2
        @u2
        x_991332e563914b27b2e9740bc30ff74b_2
        (Prims.list @u2 x_991332e563914b27b2e9740bc30ff74b_2)
        @x1
        x_b2f7b1de20a146759bb5488cf90b0df8_4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_766db2acf15bb0266ee3c14cf00b06dc @u2)))
    :qid refinement_interpretation_Tm_refine_766db2acf15bb0266ee3c14cf00b06dc))
  :named refinement_interpretation_Tm_refine_766db2acf15bb0266ee3c14cf00b06dc))
; haseq for Tm_refine_766db2acf15bb0266ee3c14cf00b06dc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(53,7-53,20); use=FStar.Reflection.Typing.fsti(53,7-53,20)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_766db2acf15bb0266ee3c14cf00b06dc @u0)))
     (Valid (Prims.hasEq @u0 x_991332e563914b27b2e9740bc30ff74b_2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_766db2acf15bb0266ee3c14cf00b06dc @u0))))
    :qid haseqTm_refine_766db2acf15bb0266ee3c14cf00b06dc))
  :named haseqTm_refine_766db2acf15bb0266ee3c14cf00b06dc))
; x: a{x << l} -> b
(declare-fun Tm_arrow_665cdc4c63f3efb69196e9c543cf5358 (Universe Universe) Term)
; kinding_Tm_arrow_665cdc4c63f3efb69196e9c543cf5358
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(51,20-53,20); use=FStar.Reflection.Typing.fsti(53,7-53,25)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_665cdc4c63f3efb69196e9c543cf5358 @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_665cdc4c63f3efb69196e9c543cf5358 @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_665cdc4c63f3efb69196e9c543cf5358))
  :named kinding_Tm_arrow_665cdc4c63f3efb69196e9c543cf5358))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(51,20-53,20); use=FStar.Reflection.Typing.fsti(53,7-53,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_665cdc4c63f3efb69196e9c543cf5358 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_665cdc4c63f3efb69196e9c543cf5358 @u2 @u3)))
    :qid FStar.Reflection.Typing_pre_typing_Tm_arrow_665cdc4c63f3efb69196e9c543cf5358))
  :named FStar.Reflection.Typing_pre_typing_Tm_arrow_665cdc4c63f3efb69196e9c543cf5358))
; interpretation_Tm_arrow_665cdc4c63f3efb69196e9c543cf5358
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(51,20-53,20); use=FStar.Reflection.Typing.fsti(53,7-53,25)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_665cdc4c63f3efb69196e9c543cf5358 @u1 @u2))
     (and
      ;; def=FStar.Reflection.Typing.fsti(51,20-53,20); use=FStar.Reflection.Typing.fsti(53,7-53,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_766db2acf15bb0266ee3c14cf00b06dc @u1))
         (HasType (ApplyTT @x0 @x3) x_52cfac2fe2347f0fedf7d4af21ffcb3a_3))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_665cdc4c63f3efb69196e9c543cf5358.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_665cdc4c63f3efb69196e9c543cf5358 @u1 @u2)))
    :qid FStar.Reflection.Typing_interpretation_Tm_arrow_665cdc4c63f3efb69196e9c543cf5358))
  :named FStar.Reflection.Typing_interpretation_Tm_arrow_665cdc4c63f3efb69196e9c543cf5358))
; binder_x_dab697217ddd1d21f42845bf0868bc5e_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_dab697217ddd1d21f42845bf0868bc5e_5
   (Tm_arrow_665cdc4c63f3efb69196e9c543cf5358 uu___255 uu___254))
  :named binder_x_dab697217ddd1d21f42845bf0868bc5e_5))

; x: a{x << l} -> b
(declare-fun Tm_arrow_4a9347e5dee3532704c654165124d09d (Universe Term Term Term Universe) Term)
; kinding_Tm_arrow_4a9347e5dee3532704c654165124d09d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(51,20-53,20); use=FStar.Reflection.Typing.fsti(53,7-53,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (HasType
     (Tm_arrow_4a9347e5dee3532704c654165124d09d @u0 @x1 @x2 @x3 @u4)
     (Tm_type (U_max @u4 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_4a9347e5dee3532704c654165124d09d @u0 @x1 @x2 @x3 @u4)
       (Tm_type (U_max @u4 @u0))))
    :qid kinding_Tm_arrow_4a9347e5dee3532704c654165124d09d))
  :named kinding_Tm_arrow_4a9347e5dee3532704c654165124d09d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(51,20-53,20); use=FStar.Reflection.Typing.fsti(53,7-53,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4a9347e5dee3532704c654165124d09d @u2 @x3 @x4 @x5 @u6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_4a9347e5dee3532704c654165124d09d @u2 @x3 @x4 @x5 @u6)))
    :qid FStar.Reflection.Typing_pre_typing_Tm_arrow_4a9347e5dee3532704c654165124d09d))
  :named FStar.Reflection.Typing_pre_typing_Tm_arrow_4a9347e5dee3532704c654165124d09d))
; interpretation_Tm_arrow_4a9347e5dee3532704c654165124d09d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(51,20-53,20); use=FStar.Reflection.Typing.fsti(53,7-53,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4a9347e5dee3532704c654165124d09d @u1 @x2 @x3 @x4 @u5))
     (and
      ;; def=FStar.Reflection.Typing.fsti(51,20-53,20); use=FStar.Reflection.Typing.fsti(53,7-53,25)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x6) @x4))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_4a9347e5dee3532704c654165124d09d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4a9347e5dee3532704c654165124d09d @u1 @x2 @x3 @x4 @u5)))
    :qid FStar.Reflection.Typing_interpretation_Tm_arrow_4a9347e5dee3532704c654165124d09d))
  :named FStar.Reflection.Typing_interpretation_Tm_arrow_4a9347e5dee3532704c654165124d09d))
(declare-fun Tm_refine_2a8426dff3200bbd44e431a6873486c8 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(53,3-58,32); use=FStar.Reflection.Typing.fsti(53,3-58,32)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_2a8426dff3200bbd44e431a6873486c8 @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_refine_2a8426dff3200bbd44e431a6873486c8 @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u1 @u0))))
    :qid refinement_kinding_Tm_refine_2a8426dff3200bbd44e431a6873486c8))
  :named refinement_kinding_Tm_refine_2a8426dff3200bbd44e431a6873486c8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(53,3-58,32); use=FStar.Reflection.Typing.fsti(53,3-58,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2a8426dff3200bbd44e431a6873486c8 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_4a9347e5dee3532704c654165124d09d @u2 @x4 @x5 @x6 @u3))
      ;; def=FStar.Reflection.Typing.fsti(56,2-58,32); use=FStar.Reflection.Typing.fsti(56,2-58,32)
      ;; def=FStar.Reflection.Typing.fsti(56,2-58,32); use=FStar.Reflection.Typing.fsti(56,2-58,32)
      (Valid
       ;; def=FStar.Reflection.Typing.fsti(56,2-58,32); use=FStar.Reflection.Typing.fsti(56,2-58,32)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x4)
        (Prims.list @u2 x_991332e563914b27b2e9740bc30ff74b_2)
        @x5
        x_b2f7b1de20a146759bb5488cf90b0df8_4))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_2a8426dff3200bbd44e431a6873486c8 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_2a8426dff3200bbd44e431a6873486c8))
  :named refinement_interpretation_Tm_refine_2a8426dff3200bbd44e431a6873486c8))
; haseq for Tm_refine_2a8426dff3200bbd44e431a6873486c8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(53,3-58,32); use=FStar.Reflection.Typing.fsti(53,3-58,32)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_refine_2a8426dff3200bbd44e431a6873486c8 @u0 @u1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_arrow_4a9347e5dee3532704c654165124d09d @u0 @x2 @x3 @x4 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u1 @u0) (Tm_refine_2a8426dff3200bbd44e431a6873486c8 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_2a8426dff3200bbd44e431a6873486c8))
  :named haseqTm_refine_2a8426dff3200bbd44e431a6873486c8))
(declare-fun FStar.Reflection.Typing.map_dec (Universe Universe Term Term Term Term) Term)



; l: list a -> f: (x: a{x << l} -> b){l << l} -> Tot (list b)
(declare-fun Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb (Universe Universe) Term)
; kinding_Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(52,7-58,32); use=FStar.Reflection.Typing.fsti(52,7-58,32)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb))
  :named kinding_Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(52,7-58,32); use=FStar.Reflection.Typing.fsti(52,7-58,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb @u2 @u3)))
    :qid FStar.Reflection.Typing_pre_typing_Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb))
  :named FStar.Reflection.Typing_pre_typing_Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb))
; interpretation_Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(52,7-58,32); use=FStar.Reflection.Typing.fsti(52,7-58,32)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb @u1 @u2))
     (and
      ;; def=FStar.Reflection.Typing.fsti(52,7-58,32); use=FStar.Reflection.Typing.fsti(52,7-58,32)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Prims.list @u1 @x3))
          (HasType @x6 (Tm_refine_2a8426dff3200bbd44e431a6873486c8 @u1 @u2 @x3 @x5 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) (Prims.list @u2 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb.1))
      (IsTotFun @x0)
      ;; def=FStar.Reflection.Typing.fsti(52,7-58,32); use=FStar.Reflection.Typing.fsti(52,7-58,32)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb.2))
      ;; def=FStar.Reflection.Typing.fsti(52,7-58,32); use=FStar.Reflection.Typing.fsti(52,7-58,32)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb.3))
      ;; def=FStar.Reflection.Typing.fsti(52,7-58,32); use=FStar.Reflection.Typing.fsti(52,7-58,32)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Prims.list @u1 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb @u1 @u2)))
    :qid FStar.Reflection.Typing_interpretation_Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb))
  :named FStar.Reflection.Typing_interpretation_Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb))
(declare-fun FStar.Reflection.Typing.map_dec@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(51,8-51,15); use=FStar.Reflection.Typing.fsti(51,8-51,15)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Reflection.Typing.fsti(51,8-51,15); use=FStar.Reflection.Typing.fsti(51,8-51,15)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.Reflection.Typing.map_dec@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       (FStar.Reflection.Typing.map_dec @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.Reflection.Typing.map_dec@tok @u0 @u1) @x2) @x3) @x4)
         @x5))
      :pattern ((FStar.Reflection.Typing.map_dec @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.Reflection.Typing.map_dec.1))
    :pattern ((FStar.Reflection.Typing.map_dec@tok @u0 @u1))
    :qid token_correspondence_FStar.Reflection.Typing.map_dec))
  :named token_correspondence_FStar.Reflection.Typing.map_dec))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(51,8-51,15); use=FStar.Reflection.Typing.fsti(51,8-51,15)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Reflection.Typing.map_dec@tok @u0 @u1)
     (Tm_arrow_9ff055f68f6ebd5c1d11da2df37199fb @u0 @u1))
    :pattern ((FStar.Reflection.Typing.map_dec@tok @u0 @u1))
    :qid function_token_typing_FStar.Reflection.Typing.map_dec))
  :named function_token_typing_FStar.Reflection.Typing.map_dec))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(51,8-51,15); use=FStar.Reflection.Typing.fsti(51,8-51,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Prims.list @u0 @x2))
      (HasType @x5 (Tm_refine_2a8426dff3200bbd44e431a6873486c8 @u0 @u1 @x2 @x4 @x3)))
     (HasType (FStar.Reflection.Typing.map_dec @u0 @u1 @x2 @x3 @x4 @x5) (Prims.list @u1 @x3)))
    :pattern ((FStar.Reflection.Typing.map_dec @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Reflection.Typing.map_dec))
  :named typing_FStar.Reflection.Typing.map_dec))
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list b)).
;   (forall (x: Prims.list b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: a) (b: Prims.list a).
;         l == b :: b ==>
;         b << l /\
;         (forall (any_result: a).
;             b == any_result ==>
;             (forall (any_result: b).
;                 f b == any_result ==> (forall (x: a). x << b ==> x << l) /\ b << l))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec map_dec’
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
        (Prims.pure_post uu___254 (Prims.list uu___254 x_52cfac2fe2347f0fedf7d4af21ffcb3a_3)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Reflection.Typing.fsti(56,2-58,32)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Reflection.Typing.fsti(56,2-58,32)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Reflection.Typing.fsti(56,2-58,32)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Reflection.Typing.fsti(56,2-58,32)
      (and
       (implies
        ;; def=FStar.Reflection.Typing.fsti(52,3-52,4); use=FStar.Reflection.Typing.fsti(56,8-56,9)
        (and
         ;; def=FStar.Reflection.Typing.fsti(52,3-52,4); use=FStar.Reflection.Typing.fsti(56,8-56,9)
         (not
          ;; def=FStar.Reflection.Typing.fsti(52,3-52,4); use=FStar.Reflection.Typing.fsti(56,8-56,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___255
            x_991332e563914b27b2e9740bc30ff74b_2
            x_b2f7b1de20a146759bb5488cf90b0df8_4)))
         ;; def=FStar.Reflection.Typing.fsti(52,3-52,4); use=FStar.Reflection.Typing.fsti(56,8-56,9)
         (not
          ;; def=FStar.Reflection.Typing.fsti(52,3-52,4); use=FStar.Reflection.Typing.fsti(56,8-56,9)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___255
            x_991332e563914b27b2e9740bc30ff74b_2
            x_b2f7b1de20a146759bb5488cf90b0df8_4))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.Reflection.Typing.fsti(56,2-58,32)
        (not
         ;; def=FStar.Reflection.Typing.fsti(52,3-52,4); use=FStar.Reflection.Typing.fsti(56,8-56,9)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___255
           x_991332e563914b27b2e9740bc30ff74b_2
           x_b2f7b1de20a146759bb5488cf90b0df8_4)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.Reflection.Typing.fsti(56,2-58,32)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_991332e563914b27b2e9740bc30ff74b_2)
           ;; def=Prims.fst(381,28-381,49); use=FStar.Reflection.Typing.fsti(56,2-58,32)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___255 x_991332e563914b27b2e9740bc30ff74b_2))
               ;; def=FStar.Reflection.Typing.fsti(52,3-58,9); use=FStar.Reflection.Typing.fsti(56,8-58,9)
               (=
                x_b2f7b1de20a146759bb5488cf90b0df8_4
                (Prims.Cons uu___255 x_991332e563914b27b2e9740bc30ff74b_2 @x1 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Reflection.Typing.fsti(56,2-58,32)
              (and
               ;; def=FStar.Reflection.Typing.fsti(53,12-53,18); use=FStar.Reflection.Typing.fsti(58,15-58,16)
               (or
                label_2
                ;; def=FStar.Reflection.Typing.fsti(53,12-53,18); use=FStar.Reflection.Typing.fsti(58,15-58,16)
                (Valid
                 ;; def=FStar.Reflection.Typing.fsti(53,12-53,18); use=FStar.Reflection.Typing.fsti(58,15-58,16)
                 (Prims.precedes
                  uu___255
                  uu___255
                  x_991332e563914b27b2e9740bc30ff74b_2
                  (Prims.list uu___255 x_991332e563914b27b2e9740bc30ff74b_2)
                  @x1
                  x_b2f7b1de20a146759bb5488cf90b0df8_4)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Reflection.Typing.fsti(56,2-58,32)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 x_991332e563914b27b2e9740bc30ff74b_2)
                   ;; def=FStar.Reflection.Typing.fsti(53,8-58,5); use=FStar.Reflection.Typing.fsti(56,2-58,32)
                   (= @x1 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Reflection.Typing.fsti(56,2-58,32)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 x_52cfac2fe2347f0fedf7d4af21ffcb3a_3)
                      ;; def=Prims.fst(578,11-578,13); use=FStar.Reflection.Typing.fsti(56,2-58,32)
                      (= (ApplyTT x_dab697217ddd1d21f42845bf0868bc5e_5 @x1) @x4))
                     ;; def=FStar.Reflection.Typing.fsti(56,2-58,32); use=FStar.Reflection.Typing.fsti(58,31-58,32)
                     (and
                      ;; def=FStar.Reflection.Typing.fsti(58,31-58,32); use=FStar.Reflection.Typing.fsti(58,31-58,32)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 x_991332e563914b27b2e9740bc30ff74b_2)
                          ;; def=FStar.Reflection.Typing.fsti(53,12-53,18); use=FStar.Reflection.Typing.fsti(58,31-58,32)
                          (Valid
                           ;; def=FStar.Reflection.Typing.fsti(53,12-53,18); use=FStar.Reflection.Typing.fsti(58,31-58,32)
                           (Prims.precedes
                            uu___255
                            uu___255
                            x_991332e563914b27b2e9740bc30ff74b_2
                            (Prims.list uu___255 x_991332e563914b27b2e9740bc30ff74b_2)
                            @x5
                            @x2)))
                         ;; def=FStar.Reflection.Typing.fsti(53,12-53,18); use=FStar.Reflection.Typing.fsti(58,31-58,32)
                         (or
                          label_3
                          ;; def=FStar.Reflection.Typing.fsti(53,12-53,18); use=FStar.Reflection.Typing.fsti(58,31-58,32)
                          (Valid
                           ;; def=FStar.Reflection.Typing.fsti(53,12-53,18); use=FStar.Reflection.Typing.fsti(58,31-58,32)
                           (Prims.precedes
                            uu___255
                            uu___255
                            x_991332e563914b27b2e9740bc30ff74b_2
                            (Prims.list uu___255 x_991332e563914b27b2e9740bc30ff74b_2)
                            @x5
                            x_b2f7b1de20a146759bb5488cf90b0df8_4))))
                        :qid @query.6))
                      ;; def=FStar.Reflection.Typing.fsti(56,2-58,32); use=FStar.Reflection.Typing.fsti(58,31-58,32)
                      (or
                       label_4
                       ;; def=FStar.Reflection.Typing.fsti(56,2-58,32); use=FStar.Reflection.Typing.fsti(58,31-58,32)
                       (Valid
                        ;; def=FStar.Reflection.Typing.fsti(56,2-58,32); use=FStar.Reflection.Typing.fsti(58,31-58,32)
                        (Prims.precedes
                         uu___255
                         uu___255
                         (Prims.list uu___255 x_991332e563914b27b2e9740bc30ff74b_2)
                         (Prims.list uu___255 x_991332e563914b27b2e9740bc30ff74b_2)
                         @x2
                         x_b2f7b1de20a146759bb5488cf90b0df8_4)))))
                    :qid @query.5)))
                 :qid @query.4))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Reflection.Typing.map_dec, 1)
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
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
; a: a -> h1: heap -> Prims.prop
(declare-fun Tm_arrow_31fe7d03224bee7fcd204111b66673d1 (Term Term Universe Universe) Term)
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
; interpretation_Tm_arrow_31fe7d03224bee7fcd204111b66673d1
;;; Fact-ids: Name FStar.Pervasives.st_bind_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(296,65-312,8); use=FStar.Pervasives.fsti(296,65-313,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.Pervasives.fsti(296,65-312,8); use=FStar.Pervasives.fsti(296,65-313,26)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Pervasives_interpretation_Tm_arrow_31fe7d03224bee7fcd204111b66673d1.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.fsti(296,65-312,8); use=FStar.Pervasives.fsti(296,65-313,26)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Pervasives_interpretation_Tm_arrow_31fe7d03224bee7fcd204111b66673d1.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x1 @x2 @u3 @u4)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_31fe7d03224bee7fcd204111b66673d1))
  :named FStar.Pervasives_interpretation_Tm_arrow_31fe7d03224bee7fcd204111b66673d1))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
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
; kinding_Tm_arrow_31fe7d03224bee7fcd204111b66673d1
;;; Fact-ids: Name FStar.Pervasives.st_bind_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(296,65-312,8); use=FStar.Pervasives.fsti(296,65-313,26)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x0 @x1 @u2 @u3) (Tm_type (U_max @u2 @u3)))
    :pattern
     ((HasType (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x0 @x1 @u2 @u3) (Tm_type (U_max @u2 @u3))))
    :qid kinding_Tm_arrow_31fe7d03224bee7fcd204111b66673d1))
  :named kinding_Tm_arrow_31fe7d03224bee7fcd204111b66673d1))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___372 () Universe)
; universe local constant
(declare-fun uu___371 () Universe)
; a : Type (Type)
(declare-fun x_f388b0796131add02148a5ebf0b45f9e_2 () Term)
; binder_x_f388b0796131add02148a5ebf0b45f9e_2
;;; Fact-ids: 
(assert
 (! (HasType x_f388b0796131add02148a5ebf0b45f9e_2 (Tm_type uu___372))
  :named binder_x_f388b0796131add02148a5ebf0b45f9e_2))
; b : Type (Type)
(declare-fun x_c2e818b25f2fad2bd8005959a26f3c90_3 () Term)
; binder_x_c2e818b25f2fad2bd8005959a26f3c90_3
;;; Fact-ids: 
(assert
 (! (HasType x_c2e818b25f2fad2bd8005959a26f3c90_3 (Tm_type uu___371))
  :named binder_x_c2e818b25f2fad2bd8005959a26f3c90_3))
; f : _: a -> _: b -> Prims.prop (_: a -> _: b -> Prims.prop)
(declare-fun x_9640b8d1c002a7a6d70c9c741c3f4e2b_4 () Term)
; _: a -> _: b -> prop
(declare-fun Tm_arrow_cc4501b881aa23b43b247017edba18f0 (Universe Universe) Term)
; kinding_Tm_arrow_cc4501b881aa23b43b247017edba18f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(60,18-60,42); use=FStar.Reflection.Typing.fsti(60,28-60,42)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_cc4501b881aa23b43b247017edba18f0 @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_cc4501b881aa23b43b247017edba18f0 @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_cc4501b881aa23b43b247017edba18f0))
  :named kinding_Tm_arrow_cc4501b881aa23b43b247017edba18f0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(60,18-60,42); use=FStar.Reflection.Typing.fsti(60,28-60,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_cc4501b881aa23b43b247017edba18f0 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_cc4501b881aa23b43b247017edba18f0 @u2 @u3)))
    :qid FStar.Reflection.Typing_pre_typing_Tm_arrow_cc4501b881aa23b43b247017edba18f0))
  :named FStar.Reflection.Typing_pre_typing_Tm_arrow_cc4501b881aa23b43b247017edba18f0))
; interpretation_Tm_arrow_cc4501b881aa23b43b247017edba18f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(60,18-60,42); use=FStar.Reflection.Typing.fsti(60,28-60,42)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cc4501b881aa23b43b247017edba18f0 @u1 @u2))
     (and
      ;; def=FStar.Reflection.Typing.fsti(60,18-60,42); use=FStar.Reflection.Typing.fsti(60,28-60,42)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 x_f388b0796131add02148a5ebf0b45f9e_2)
          (HasType @x4 x_c2e818b25f2fad2bd8005959a26f3c90_3))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_cc4501b881aa23b43b247017edba18f0.1))
      (IsTotFun @x0)
      ;; def=FStar.Reflection.Typing.fsti(60,18-60,42); use=FStar.Reflection.Typing.fsti(60,28-60,42)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 x_f388b0796131add02148a5ebf0b45f9e_2) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_cc4501b881aa23b43b247017edba18f0.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cc4501b881aa23b43b247017edba18f0 @u1 @u2)))
    :qid FStar.Reflection.Typing_interpretation_Tm_arrow_cc4501b881aa23b43b247017edba18f0))
  :named FStar.Reflection.Typing_interpretation_Tm_arrow_cc4501b881aa23b43b247017edba18f0))
; binder_x_9640b8d1c002a7a6d70c9c741c3f4e2b_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_9640b8d1c002a7a6d70c9c741c3f4e2b_4
   (Tm_arrow_cc4501b881aa23b43b247017edba18f0 uu___372 uu___371))
  :named binder_x_9640b8d1c002a7a6d70c9c741c3f4e2b_4))
; xs : Prims.list a (Prims.list a)
(declare-fun x_19eab6b0ff9b62f6341aaf4792aa1eae_5 () Term)
; binder_x_19eab6b0ff9b62f6341aaf4792aa1eae_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_19eab6b0ff9b62f6341aaf4792aa1eae_5
   (Prims.list uu___372 x_f388b0796131add02148a5ebf0b45f9e_2))
  :named binder_x_19eab6b0ff9b62f6341aaf4792aa1eae_5))
; ys : Prims.list b (Prims.list b)
(declare-fun x_fda33667f6cb349b5ec9131093dcb11a_6 () Term)
; binder_x_fda33667f6cb349b5ec9131093dcb11a_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_fda33667f6cb349b5ec9131093dcb11a_6
   (Prims.list uu___371 x_c2e818b25f2fad2bd8005959a26f3c90_3))
  :named binder_x_fda33667f6cb349b5ec9131093dcb11a_6))

(declare-fun Tm_refine_a271797489a278dfe3a5f7273ead6b66 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(60,45-64,14); use=FStar.Reflection.Typing.fsti(60,45-64,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_a271797489a278dfe3a5f7273ead6b66 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_a271797489a278dfe3a5f7273ead6b66 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a271797489a278dfe3a5f7273ead6b66))
  :named refinement_kinding_Tm_refine_a271797489a278dfe3a5f7273ead6b66))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(60,45-64,14); use=FStar.Reflection.Typing.fsti(60,45-64,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a271797489a278dfe3a5f7273ead6b66 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x6))
      ;; def=FStar.Reflection.Typing.fsti(60,45-64,14); use=FStar.Reflection.Typing.fsti(60,45-64,14)
      ;; def=FStar.Reflection.Typing.fsti(60,45-64,14); use=FStar.Reflection.Typing.fsti(60,45-64,14)
      (or
       ;; def=FStar.Reflection.Typing.fsti(61,2-64,14); use=FStar.Reflection.Typing.fsti(61,2-64,14)
       (Valid
        ;; def=FStar.Reflection.Typing.fsti(61,2-64,14); use=FStar.Reflection.Typing.fsti(61,2-64,14)
        (Prims.precedes
         @u3
         @u3
         (Prims.list @u3 @x4)
         (Prims.list @u3 x_f388b0796131add02148a5ebf0b45f9e_2)
         @x5
         x_19eab6b0ff9b62f6341aaf4792aa1eae_5))
       ;; def=FStar.Reflection.Typing.fsti(60,45-64,14); use=FStar.Reflection.Typing.fsti(60,45-64,14)
       (and
        ;; def=FStar.Reflection.Typing.fsti(60,45-60,47); use=FStar.Reflection.Typing.fsti(60,45-60,47)
        (Valid
         ;; def=FStar.Reflection.Typing.fsti(60,45-60,47); use=FStar.Reflection.Typing.fsti(60,45-60,47)
         (Prims.op_Equals_Equals_Equals
          @u3
          (Prims.list @u3 @x4)
          (Prims.list @u3 x_f388b0796131add02148a5ebf0b45f9e_2)
          @x5
          x_19eab6b0ff9b62f6341aaf4792aa1eae_5))
        ;; def=FStar.Reflection.Typing.fsti(61,2-64,14); use=FStar.Reflection.Typing.fsti(61,2-64,14)
        (Valid
         ;; def=FStar.Reflection.Typing.fsti(61,2-64,14); use=FStar.Reflection.Typing.fsti(61,2-64,14)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 @x6)
          (Prims.list @u2 x_c2e818b25f2fad2bd8005959a26f3c90_3)
          @x1
          x_fda33667f6cb349b5ec9131093dcb11a_6))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a271797489a278dfe3a5f7273ead6b66 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_a271797489a278dfe3a5f7273ead6b66))
  :named refinement_interpretation_Tm_refine_a271797489a278dfe3a5f7273ead6b66))
; haseq for Tm_refine_a271797489a278dfe3a5f7273ead6b66
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(60,45-64,14); use=FStar.Reflection.Typing.fsti(60,45-64,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a271797489a278dfe3a5f7273ead6b66 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x4))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_a271797489a278dfe3a5f7273ead6b66 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_a271797489a278dfe3a5f7273ead6b66))
  :named haseqTm_refine_a271797489a278dfe3a5f7273ead6b66))
(declare-fun FStar.Reflection.Typing.zip2prop (Universe Universe Term Term Term Term Term) Term)


; f: (_: a -> _: b -> prop) -> xs: list a -> ys: list b {xs << xs \/ xs === xs /\ ys << ys} -> prop
(declare-fun Tm_arrow_320252280ff65acdfa7f9edc5f609741 (Universe Universe) Term)
; kinding_Tm_arrow_320252280ff65acdfa7f9edc5f609741
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(60,18-64,14); use=FStar.Reflection.Typing.fsti(60,28-64,14)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_320252280ff65acdfa7f9edc5f609741 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_320252280ff65acdfa7f9edc5f609741 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_320252280ff65acdfa7f9edc5f609741))
  :named kinding_Tm_arrow_320252280ff65acdfa7f9edc5f609741))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(60,18-64,14); use=FStar.Reflection.Typing.fsti(60,28-64,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_320252280ff65acdfa7f9edc5f609741 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_320252280ff65acdfa7f9edc5f609741 @u2 @u3)))
    :qid FStar.Reflection.Typing_pre_typing_Tm_arrow_320252280ff65acdfa7f9edc5f609741))
  :named FStar.Reflection.Typing_pre_typing_Tm_arrow_320252280ff65acdfa7f9edc5f609741))
; interpretation_Tm_arrow_320252280ff65acdfa7f9edc5f609741
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(60,18-64,14); use=FStar.Reflection.Typing.fsti(60,28-64,14)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_320252280ff65acdfa7f9edc5f609741 @u1 @u2))
     (and
      ;; def=FStar.Reflection.Typing.fsti(60,18-64,14); use=FStar.Reflection.Typing.fsti(60,28-64,14)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x3 @x4 @u1 @u2))
          (HasType @x6 (Prims.list @u1 @x3))
          (HasType @x7 (Tm_refine_a271797489a278dfe3a5f7273ead6b66 @u2 @u1 @x3 @x6 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7)
          Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_320252280ff65acdfa7f9edc5f609741.1))
      (IsTotFun @x0)
      ;; def=FStar.Reflection.Typing.fsti(60,18-64,14); use=FStar.Reflection.Typing.fsti(60,28-64,14)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_320252280ff65acdfa7f9edc5f609741.2))
      ;; def=FStar.Reflection.Typing.fsti(60,18-64,14); use=FStar.Reflection.Typing.fsti(60,28-64,14)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_320252280ff65acdfa7f9edc5f609741.3))
      ;; def=FStar.Reflection.Typing.fsti(60,18-64,14); use=FStar.Reflection.Typing.fsti(60,28-64,14)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x3 @x4 @u1 @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_320252280ff65acdfa7f9edc5f609741.4))
      ;; def=FStar.Reflection.Typing.fsti(60,18-64,14); use=FStar.Reflection.Typing.fsti(60,28-64,14)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x3 @x4 @u1 @u2))
          (HasType @x6 (Prims.list @u1 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.Reflection.Typing_interpretation_Tm_arrow_320252280ff65acdfa7f9edc5f609741.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_320252280ff65acdfa7f9edc5f609741 @u1 @u2)))
    :qid FStar.Reflection.Typing_interpretation_Tm_arrow_320252280ff65acdfa7f9edc5f609741))
  :named FStar.Reflection.Typing_interpretation_Tm_arrow_320252280ff65acdfa7f9edc5f609741))
(declare-fun FStar.Reflection.Typing.zip2prop@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(60,8-60,16); use=FStar.Reflection.Typing.fsti(60,8-60,16)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Reflection.Typing.fsti(60,8-60,16); use=FStar.Reflection.Typing.fsti(60,8-60,16)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.Reflection.Typing.zip2prop@tok @u0 @u1) @x2) @x3) @x4)
         @x5)
        @x6)
       (FStar.Reflection.Typing.zip2prop @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.Reflection.Typing.zip2prop@tok @u0 @u1) @x2) @x3) @x4)
          @x5)
         @x6))
      :pattern ((FStar.Reflection.Typing.zip2prop @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_FStar.Reflection.Typing.zip2prop.1))
    :pattern ((FStar.Reflection.Typing.zip2prop@tok @u0 @u1))
    :qid token_correspondence_FStar.Reflection.Typing.zip2prop))
  :named token_correspondence_FStar.Reflection.Typing.zip2prop))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(60,8-60,16); use=FStar.Reflection.Typing.fsti(60,8-60,16)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Reflection.Typing.zip2prop@tok @u0 @u1)
     (Tm_arrow_320252280ff65acdfa7f9edc5f609741 @u0 @u1))
    :pattern ((FStar.Reflection.Typing.zip2prop@tok @u0 @u1))
    :qid function_token_typing_FStar.Reflection.Typing.zip2prop))
  :named function_token_typing_FStar.Reflection.Typing.zip2prop))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(60,8-60,16); use=FStar.Reflection.Typing.fsti(60,8-60,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x2 @x3 @u0 @u1))
      (HasType @x5 (Prims.list @u0 @x2))
      (HasType @x6 (Tm_refine_a271797489a278dfe3a5f7273ead6b66 @u1 @u0 @x2 @x5 @x3)))
     (HasType (FStar.Reflection.Typing.zip2prop @u0 @u1 @x2 @x3 @x4 @x5 @x6) Prims.prop))
    :pattern ((FStar.Reflection.Typing.zip2prop @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Reflection.Typing.zip2prop))
  :named typing_FStar.Reflection.Typing.zip2prop))
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.prop).
;   (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;   ~(Nil? (xs, ys)._1 && Nil? (xs, ys)._2) ==>
;   (forall (b: a) (b: Prims.list a) (b: b) (b: Prims.list b).
;       (xs, ys) == (b :: b, b :: b) ==> f b b ==> b << xs \/ b === xs /\ b << ys)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec zip2prop’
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
       (HasType @x0 (Prims.pure_post U_zero Prims.prop))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Reflection.Typing.fsti(61,2-64,14)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Reflection.Typing.fsti(61,2-64,14)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Reflection.Typing.fsti(61,2-64,14)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1))
       ;; def=Prims.fst(355,19-355,21); use=FStar.Reflection.Typing.fsti(61,2-64,14)
       (not
        ;; def=FStar.Reflection.Typing.fsti(62,4-62,10); use=FStar.Reflection.Typing.fsti(62,4-62,10)
        (and
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___372
           x_f388b0796131add02148a5ebf0b45f9e_2
           (FStar.Pervasives.Native.__proj__Mktuple2__item___1
            uu___372
            uu___371
            (Prims.list uu___372 x_f388b0796131add02148a5ebf0b45f9e_2)
            (Prims.list uu___371 x_c2e818b25f2fad2bd8005959a26f3c90_3)
            (FStar.Pervasives.Native.Mktuple2
             uu___372
             uu___371
             (Prims.list uu___372 x_f388b0796131add02148a5ebf0b45f9e_2)
             (Prims.list uu___371 x_c2e818b25f2fad2bd8005959a26f3c90_3)
             x_19eab6b0ff9b62f6341aaf4792aa1eae_5
             x_fda33667f6cb349b5ec9131093dcb11a_6))))
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___371
           x_c2e818b25f2fad2bd8005959a26f3c90_3
           (FStar.Pervasives.Native.__proj__Mktuple2__item___2
            uu___372
            uu___371
            (Prims.list uu___372 x_f388b0796131add02148a5ebf0b45f9e_2)
            (Prims.list uu___371 x_c2e818b25f2fad2bd8005959a26f3c90_3)
            (FStar.Pervasives.Native.Mktuple2
             uu___372
             uu___371
             (Prims.list uu___372 x_f388b0796131add02148a5ebf0b45f9e_2)
             (Prims.list uu___371 x_c2e818b25f2fad2bd8005959a26f3c90_3)
             x_19eab6b0ff9b62f6341aaf4792aa1eae_5
             x_fda33667f6cb349b5ec9131093dcb11a_6)))))))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Reflection.Typing.fsti(61,2-64,14)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 x_f388b0796131add02148a5ebf0b45f9e_2)
         ;; def=Prims.fst(381,28-381,49); use=FStar.Reflection.Typing.fsti(61,2-64,14)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (Prims.list uu___372 x_f388b0796131add02148a5ebf0b45f9e_2))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Reflection.Typing.fsti(61,2-64,14)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 x_c2e818b25f2fad2bd8005959a26f3c90_3)
               ;; def=Prims.fst(381,28-381,49); use=FStar.Reflection.Typing.fsti(61,2-64,14)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (Prims.list uu___371 x_c2e818b25f2fad2bd8005959a26f3c90_3))
                   ;; def=FStar.Reflection.Typing.fsti(61,8-63,16); use=FStar.Reflection.Typing.fsti(61,8-63,16)
                   (=
                    (FStar.Pervasives.Native.Mktuple2
                     uu___372
                     uu___371
                     (Prims.list uu___372 x_f388b0796131add02148a5ebf0b45f9e_2)
                     (Prims.list uu___371 x_c2e818b25f2fad2bd8005959a26f3c90_3)
                     x_19eab6b0ff9b62f6341aaf4792aa1eae_5
                     x_fda33667f6cb349b5ec9131093dcb11a_6)
                    (FStar.Pervasives.Native.Mktuple2
                     uu___372
                     uu___371
                     (Prims.list uu___372 x_f388b0796131add02148a5ebf0b45f9e_2)
                     (Prims.list uu___371 x_c2e818b25f2fad2bd8005959a26f3c90_3)
                     (Prims.Cons uu___372 x_f388b0796131add02148a5ebf0b45f9e_2 @x1 @x2)
                     (Prims.Cons uu___371 x_c2e818b25f2fad2bd8005959a26f3c90_3 @x3 @x4)))
                   ;; def=FStar.Reflection.Typing.fsti(63,20-63,25); use=FStar.Reflection.Typing.fsti(63,20-63,25)
                   (Valid
                    ;; def=FStar.Reflection.Typing.fsti(63,20-63,25); use=FStar.Reflection.Typing.fsti(63,20-63,25)
                    (ApplyTT (ApplyTT x_9640b8d1c002a7a6d70c9c741c3f4e2b_4 @x1) @x3)))
                  ;; def=FStar.Reflection.Typing.fsti(60,45-64,14); use=FStar.Reflection.Typing.fsti(63,43-63,45)
                  (or
                   label_1
                   ;; def=FStar.Reflection.Typing.fsti(61,2-64,14); use=FStar.Reflection.Typing.fsti(63,43-63,45)
                   (Valid
                    ;; def=FStar.Reflection.Typing.fsti(61,2-64,14); use=FStar.Reflection.Typing.fsti(63,43-63,45)
                    (Prims.precedes
                     uu___372
                     uu___372
                     (Prims.list uu___372 x_f388b0796131add02148a5ebf0b45f9e_2)
                     (Prims.list uu___372 x_f388b0796131add02148a5ebf0b45f9e_2)
                     @x2
                     x_19eab6b0ff9b62f6341aaf4792aa1eae_5))
                   ;; def=FStar.Reflection.Typing.fsti(60,45-64,14); use=FStar.Reflection.Typing.fsti(63,43-63,45)
                   (and
                    ;; def=FStar.Reflection.Typing.fsti(60,45-60,47); use=FStar.Reflection.Typing.fsti(63,43-63,45)
                    (Valid
                     ;; def=FStar.Reflection.Typing.fsti(60,45-60,47); use=FStar.Reflection.Typing.fsti(63,43-63,45)
                     (Prims.op_Equals_Equals_Equals
                      uu___372
                      (Prims.list uu___372 x_f388b0796131add02148a5ebf0b45f9e_2)
                      (Prims.list uu___372 x_f388b0796131add02148a5ebf0b45f9e_2)
                      @x2
                      x_19eab6b0ff9b62f6341aaf4792aa1eae_5))
                    ;; def=FStar.Reflection.Typing.fsti(61,2-64,14); use=FStar.Reflection.Typing.fsti(63,43-63,45)
                    (Valid
                     ;; def=FStar.Reflection.Typing.fsti(61,2-64,14); use=FStar.Reflection.Typing.fsti(63,43-63,45)
                     (Prims.precedes
                      uu___371
                      uu___371
                      (Prims.list uu___371 x_c2e818b25f2fad2bd8005959a26f3c90_3)
                      (Prims.list uu___371 x_c2e818b25f2fad2bd8005959a26f3c90_3)
                      @x4
                      x_fda33667f6cb349b5ec9131093dcb11a_6)))))
                 :qid @query.5)))
              :qid @query.4)))
           :qid @query.3)))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Reflection.Typing.zip2prop, 1)
; STATUS: unsat
