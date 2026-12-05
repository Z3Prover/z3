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
(declare-fun FStar.Sealed.Inhabited.is_sealed (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.seal (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed (Universe Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed_ (Universe Term Term) Term)
(declare-fun FStar.Sealed.seal (Universe Term Term) Term)
(declare-fun FStar.Sealed.sealed (Universe Term) Term)
(declare-fun FStar.Stubs.Reflection.Types.term () Term)
(declare-fun FStar.Stubs.Reflection.Types.typ () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbinding (Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbinding_@ppname (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbinding_@sort (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbinding_@uniq (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.binding () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.ppname_t () Term)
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
(declare-fun FStar.Tactics.NamedView.binding () Term)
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
(declare-fun Prims.l_True () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.string () Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_7e75d739e79b03c778243bc861740e44 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Mkbinding ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 335)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Mkbinding
    (FStar.Stubs.Reflection.V2.Data.Mkbinding_@uniq __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mkbinding_@sort __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mkbinding_@ppname __@x0)))))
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
;;; Fact-ids: Name FStar.Sealed.sealed; Namespace FStar.Sealed
(assert
 (! ;; def=FStar.Sealed.fsti(34,9-34,15); use=FStar.Sealed.fsti(34,9-34,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Sealed.sealed @u0 @x1)))
    :pattern ((FStar.Sealed.sealed @u0 @x1))
    :qid constructor_distinct_FStar.Sealed.sealed))
  :named constructor_distinct_FStar.Sealed.sealed))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 110 (Term_constr_id FStar.Stubs.Reflection.Types.term))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.term))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binding; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinding; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12); use=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 335 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Mkbinding @x0 @x1 @x2)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbinding @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mkbinding))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mkbinding))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binding; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinding; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 329 (Term_constr_id FStar.Stubs.Reflection.V2.Data.binding))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.binding))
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
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binding; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinding; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12); use=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mkbinding @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.binding)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.ppname_t)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mkbinding @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.binding))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Mkbinding))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Mkbinding))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binding; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinding; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12); use=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.ppname_t))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Mkbinding @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.binding))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Mkbinding @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.binding))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mkbinding@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mkbinding@tok))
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
; Equation for FStar.Stubs.Reflection.Types.typ
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= FStar.Stubs.Reflection.Types.typ FStar.Stubs.Reflection.Types.term)
  :named equation_FStar.Stubs.Reflection.Types.typ))
; Equation for FStar.Stubs.Reflection.V2.Data.ppname_t
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ppname_t; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.ppname_t
   (FStar.Sealed.Inhabited.sealed U_zero Prims.string (BoxString (FString_const 0))))
  :named equation_FStar.Stubs.Reflection.V2.Data.ppname_t))
; Equation for FStar.Tactics.NamedView.binding
;;; Fact-ids: Name FStar.Tactics.NamedView.binding; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.binding FStar.Stubs.Reflection.V2.Data.binding)
  :named equation_FStar.Tactics.NamedView.binding))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binding; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinding; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12); use=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.binding)
     (is-FStar.Stubs.Reflection.V2.Data.Mkbinding @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.binding))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.binding))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.binding))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.term))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.typ (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.typ))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ppname_t; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.ppname_t (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.ppname_t))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.binding; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.binding (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.binding))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binding; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinding; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.binding (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.binding@tok))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binding; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinding; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12); use=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mkbinding_@ppname
      (FStar.Stubs.Reflection.V2.Data.Mkbinding @x0 @x1 @x2))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbinding @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinding_@ppname))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinding_@ppname))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binding; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinding; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12); use=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mkbinding_@sort
      (FStar.Stubs.Reflection.V2.Data.Mkbinding @x0 @x1 @x2))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbinding @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinding_@sort))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinding_@sort))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binding; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinding; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12); use=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mkbinding_@uniq
      (FStar.Stubs.Reflection.V2.Data.Mkbinding @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbinding @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinding_@uniq))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinding_@uniq))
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
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binding; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinding; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12); use=FStar.Stubs.Reflection.V2.Data.fsti(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mkbinding @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.binding)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Mkbinding @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Mkbinding @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.Mkbinding @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mkbinding @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.binding))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mkbinding))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mkbinding))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.term))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.typ (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.typ))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ppname_t; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.ppname_t (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.ppname_t))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.binding; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.binding (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.binding))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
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
(declare-fun FStar.Tactics.V2.Logic.l_revert_all (Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.V2.Logic.l_revert_all@tok () Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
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
 (! ;; def=FStar.Tactics.V2.Logic.fst(38,45-38,49); use=FStar.Tactics.V2.Logic.fst(39,4-41,53)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Logic_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Logic_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Logic.fst(38,45-38,49); use=FStar.Tactics.V2.Logic.fst(39,4-41,53)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.V2.Logic.fst(38,45-38,49); use=FStar.Tactics.V2.Logic.fst(39,4-41,53)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Logic_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Logic_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Logic_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))

; Encoding query formula : forall (bs: Prims.list FStar.Tactics.NamedView.binding).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? bs) /\ ~(Cons? bs) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec l_revert_all’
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
      (HasType @x0 (Prims.list U_zero FStar.Tactics.NamedView.binding))
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Logic.fst(39,4-41,53)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Logic.fst(39,4-41,53)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Logic.fst(39,4-41,53)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Logic.fst(39,4-41,53)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Logic.fst(39,4-41,53)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Logic.fst(39,4-41,53)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(39,4-41,53)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(39,4-41,53)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4))
             ;; def=FStar.Tactics.V2.Logic.fst(38,22-38,24); use=FStar.Tactics.V2.Logic.fst(39,10-39,12)
             (not
              ;; def=FStar.Tactics.V2.Logic.fst(38,22-38,24); use=FStar.Tactics.V2.Logic.fst(39,10-39,12)
              (BoxBool_proj_0 (Prims.uu___is_Nil U_zero FStar.Tactics.NamedView.binding @x0)))
             ;; def=FStar.Tactics.V2.Logic.fst(38,22-38,24); use=FStar.Tactics.V2.Logic.fst(39,10-39,12)
             (not
              ;; def=FStar.Tactics.V2.Logic.fst(38,22-38,24); use=FStar.Tactics.V2.Logic.fst(39,10-39,12)
              (BoxBool_proj_0 (Prims.uu___is_Cons U_zero FStar.Tactics.NamedView.binding @x0))))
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

; QUERY ID: (FStar.Tactics.V2.Logic.l_revert_all, 1)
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
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.And (Term Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.And_@_0 (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.And_@_1 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.App (Term Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.App_@_0 (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.App_@_1 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.BoolEq (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.BoolEq_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.Comp (Term Term Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Comp_@_0 (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Comp_@_1 (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Comp_@_2 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.Eq (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Eq_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.Exists (Term Term Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Exists_@_0 (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Exists_@_1 (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Exists_@_2 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.FV (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.FV_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.F_Unknown () Term)
; data constructor proxy: FStar.Reflection.V2.Formula.F_Unknown
(declare-fun FStar.Reflection.V2.Formula.F_Unknown@tok () Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.False_ () Term)
; data constructor proxy: FStar.Reflection.V2.Formula.False_
(declare-fun FStar.Reflection.V2.Formula.False_@tok () Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.Forall (Term Term Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Forall_@_0 (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Forall_@_1 (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Forall_@_2 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.Ge () Term)
; data constructor proxy: FStar.Reflection.V2.Formula.Ge
(declare-fun FStar.Reflection.V2.Formula.Ge@tok () Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.Gt () Term)
; data constructor proxy: FStar.Reflection.V2.Formula.Gt
(declare-fun FStar.Reflection.V2.Formula.Gt@tok () Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.Iff (Term Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Iff_@_0 (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Iff_@_1 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.Implies (Term Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Implies_@_0 (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Implies_@_1 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.IntLit (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.IntLit_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.Le () Term)
; data constructor proxy: FStar.Reflection.V2.Formula.Le
(declare-fun FStar.Reflection.V2.Formula.Le@tok () Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.Lt () Term)
; data constructor proxy: FStar.Reflection.V2.Formula.Lt
(declare-fun FStar.Reflection.V2.Formula.Lt@tok () Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.Name (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Name_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.Not (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Not_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.Or (Term Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Or_@_0 (Term) Term)
; Projector
(declare-fun FStar.Reflection.V2.Formula.Or_@_1 (Term) Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.True_ () Term)
; data constructor proxy: FStar.Reflection.V2.Formula.True_
(declare-fun FStar.Reflection.V2.Formula.True_@tok () Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.comparison () Term)
; Constructor
(declare-fun FStar.Reflection.V2.Formula.formula () Term)
(declare-fun FStar.Stubs.Reflection.Types.env () Term)
(declare-fun FStar.Stubs.Reflection.Types.fv () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbv_view (Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbv_view_@index (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbv_view_@ppname (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbv_view_@sort (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view (Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.bv_view () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.namedv_view () Term)
(declare-fun FStar.Tactics.NamedView.bv () Term)
(declare-fun FStar.Tactics.NamedView.namedv () Term)
(declare-fun FStar.Tactics.NamedView.term () Term)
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
(define-fun is-FStar.Reflection.V2.Formula.And ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 161)
  (=
   __@x0
   (FStar.Reflection.V2.Formula.And
    (FStar.Reflection.V2.Formula.And_@_0 __@x0)
    (FStar.Reflection.V2.Formula.And_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.App ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 196)
  (=
   __@x0
   (FStar.Reflection.V2.Formula.App
    (FStar.Reflection.V2.Formula.App_@_0 __@x0)
    (FStar.Reflection.V2.Formula.App_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.BoolEq ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 114)
  (= __@x0 (FStar.Reflection.V2.Formula.BoolEq (FStar.Reflection.V2.Formula.BoolEq_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.Comp ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 156)
  (=
   __@x0
   (FStar.Reflection.V2.Formula.Comp
    (FStar.Reflection.V2.Formula.Comp_@_0 __@x0)
    (FStar.Reflection.V2.Formula.Comp_@_1 __@x0)
    (FStar.Reflection.V2.Formula.Comp_@_2 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.Eq ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 109)
  (= __@x0 (FStar.Reflection.V2.Formula.Eq (FStar.Reflection.V2.Formula.Eq_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.Exists ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 191)
  (=
   __@x0
   (FStar.Reflection.V2.Formula.Exists
    (FStar.Reflection.V2.Formula.Exists_@_0 __@x0)
    (FStar.Reflection.V2.Formula.Exists_@_1 __@x0)
    (FStar.Reflection.V2.Formula.Exists_@_2 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.FV ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 206)
  (= __@x0 (FStar.Reflection.V2.Formula.FV (FStar.Reflection.V2.Formula.FV_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.F_Unknown ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 216) (= __@x0 FStar.Reflection.V2.Formula.F_Unknown)))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.False_ ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 154) (= __@x0 FStar.Reflection.V2.Formula.False_)))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.Forall ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 186)
  (=
   __@x0
   (FStar.Reflection.V2.Formula.Forall
    (FStar.Reflection.V2.Formula.Forall_@_0 __@x0)
    (FStar.Reflection.V2.Formula.Forall_@_1 __@x0)
    (FStar.Reflection.V2.Formula.Forall_@_2 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.Ge ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 125) (= __@x0 FStar.Reflection.V2.Formula.Ge)))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.Gt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 123) (= __@x0 FStar.Reflection.V2.Formula.Gt)))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.Iff ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 181)
  (=
   __@x0
   (FStar.Reflection.V2.Formula.Iff
    (FStar.Reflection.V2.Formula.Iff_@_0 __@x0)
    (FStar.Reflection.V2.Formula.Iff_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.Implies ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 176)
  (=
   __@x0
   (FStar.Reflection.V2.Formula.Implies
    (FStar.Reflection.V2.Formula.Implies_@_0 __@x0)
    (FStar.Reflection.V2.Formula.Implies_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.IntLit ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 211)
  (= __@x0 (FStar.Reflection.V2.Formula.IntLit (FStar.Reflection.V2.Formula.IntLit_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.Le ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Reflection.V2.Formula.Le)))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.Lt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 119) (= __@x0 FStar.Reflection.V2.Formula.Lt)))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.Name ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 201)
  (= __@x0 (FStar.Reflection.V2.Formula.Name (FStar.Reflection.V2.Formula.Name_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.Not ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 171)
  (= __@x0 (FStar.Reflection.V2.Formula.Not (FStar.Reflection.V2.Formula.Not_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.Or ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 166)
  (=
   __@x0
   (FStar.Reflection.V2.Formula.Or
    (FStar.Reflection.V2.Formula.Or_@_0 __@x0)
    (FStar.Reflection.V2.Formula.Or_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Reflection.V2.Formula.True_ ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 152) (= __@x0 FStar.Reflection.V2.Formula.True_)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Mkbv_view ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 301)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Mkbv_view
    (FStar.Stubs.Reflection.V2.Data.Mkbv_view_@index __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mkbv_view_@sort __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mkbv_view_@ppname __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Mknamedv_view ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 285)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Mknamedv_view
    (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname __@x0)))))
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
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(63,4-63,7); use=FStar.Reflection.V2.Formula.fst(63,4-63,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 161 (Term_constr_id (FStar.Reflection.V2.Formula.And @x0 @x1)))
    :pattern ((FStar.Reflection.V2.Formula.And @x0 @x1))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.And))
  :named constructor_distinct_FStar.Reflection.V2.Formula.And))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(70,4-70,7); use=FStar.Reflection.V2.Formula.fst(70,4-70,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 196 (Term_constr_id (FStar.Reflection.V2.Formula.App @x0 @x1)))
    :pattern ((FStar.Reflection.V2.Formula.App @x0 @x1))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.App))
  :named constructor_distinct_FStar.Reflection.V2.Formula.App))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(55,4-55,10); use=FStar.Reflection.V2.Formula.fst(55,4-55,10)
  (forall ((@x0 Term))
   (! (= 114 (Term_constr_id (FStar.Reflection.V2.Formula.BoolEq @x0)))
    :pattern ((FStar.Reflection.V2.Formula.BoolEq @x0))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.BoolEq))
  :named constructor_distinct_FStar.Reflection.V2.Formula.BoolEq))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(62,4-62,8); use=FStar.Reflection.V2.Formula.fst(62,4-62,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 156 (Term_constr_id (FStar.Reflection.V2.Formula.Comp @x0 @x1 @x2)))
    :pattern ((FStar.Reflection.V2.Formula.Comp @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.Comp))
  :named constructor_distinct_FStar.Reflection.V2.Formula.Comp))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(54,4-54,6); use=FStar.Reflection.V2.Formula.fst(54,4-54,6)
  (forall ((@x0 Term))
   (! (= 109 (Term_constr_id (FStar.Reflection.V2.Formula.Eq @x0)))
    :pattern ((FStar.Reflection.V2.Formula.Eq @x0))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.Eq))
  :named constructor_distinct_FStar.Reflection.V2.Formula.Eq))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(69,4-69,10); use=FStar.Reflection.V2.Formula.fst(69,4-69,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 191 (Term_constr_id (FStar.Reflection.V2.Formula.Exists @x0 @x1 @x2)))
    :pattern ((FStar.Reflection.V2.Formula.Exists @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.Exists))
  :named constructor_distinct_FStar.Reflection.V2.Formula.Exists))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(72,4-72,6); use=FStar.Reflection.V2.Formula.fst(72,4-72,6)
  (forall ((@x0 Term))
   (! (= 206 (Term_constr_id (FStar.Reflection.V2.Formula.FV @x0)))
    :pattern ((FStar.Reflection.V2.Formula.FV @x0))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.FV))
  :named constructor_distinct_FStar.Reflection.V2.Formula.FV))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= 216 (Term_constr_id FStar.Reflection.V2.Formula.F_Unknown))
  :named constructor_distinct_FStar.Reflection.V2.Formula.F_Unknown))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= 154 (Term_constr_id FStar.Reflection.V2.Formula.False_))
  :named constructor_distinct_FStar.Reflection.V2.Formula.False_))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(68,4-68,10); use=FStar.Reflection.V2.Formula.fst(68,4-68,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 186 (Term_constr_id (FStar.Reflection.V2.Formula.Forall @x0 @x1 @x2)))
    :pattern ((FStar.Reflection.V2.Formula.Forall @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.Forall))
  :named constructor_distinct_FStar.Reflection.V2.Formula.Forall))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= 125 (Term_constr_id FStar.Reflection.V2.Formula.Ge))
  :named constructor_distinct_FStar.Reflection.V2.Formula.Ge))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= 123 (Term_constr_id FStar.Reflection.V2.Formula.Gt))
  :named constructor_distinct_FStar.Reflection.V2.Formula.Gt))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(67,4-67,7); use=FStar.Reflection.V2.Formula.fst(67,4-67,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 181 (Term_constr_id (FStar.Reflection.V2.Formula.Iff @x0 @x1)))
    :pattern ((FStar.Reflection.V2.Formula.Iff @x0 @x1))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.Iff))
  :named constructor_distinct_FStar.Reflection.V2.Formula.Iff))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(66,4-66,11); use=FStar.Reflection.V2.Formula.fst(66,4-66,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 176 (Term_constr_id (FStar.Reflection.V2.Formula.Implies @x0 @x1)))
    :pattern ((FStar.Reflection.V2.Formula.Implies @x0 @x1))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.Implies))
  :named constructor_distinct_FStar.Reflection.V2.Formula.Implies))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(73,4-73,10); use=FStar.Reflection.V2.Formula.fst(73,4-73,10)
  (forall ((@x0 Term))
   (! (= 211 (Term_constr_id (FStar.Reflection.V2.Formula.IntLit @x0)))
    :pattern ((FStar.Reflection.V2.Formula.IntLit @x0))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.IntLit))
  :named constructor_distinct_FStar.Reflection.V2.Formula.IntLit))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= 121 (Term_constr_id FStar.Reflection.V2.Formula.Le))
  :named constructor_distinct_FStar.Reflection.V2.Formula.Le))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= 119 (Term_constr_id FStar.Reflection.V2.Formula.Lt))
  :named constructor_distinct_FStar.Reflection.V2.Formula.Lt))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(71,4-71,8); use=FStar.Reflection.V2.Formula.fst(71,4-71,8)
  (forall ((@x0 Term))
   (! (= 201 (Term_constr_id (FStar.Reflection.V2.Formula.Name @x0)))
    :pattern ((FStar.Reflection.V2.Formula.Name @x0))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.Name))
  :named constructor_distinct_FStar.Reflection.V2.Formula.Name))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(65,4-65,7); use=FStar.Reflection.V2.Formula.fst(65,4-65,7)
  (forall ((@x0 Term))
   (! (= 171 (Term_constr_id (FStar.Reflection.V2.Formula.Not @x0)))
    :pattern ((FStar.Reflection.V2.Formula.Not @x0))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.Not))
  :named constructor_distinct_FStar.Reflection.V2.Formula.Not))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(64,4-64,6); use=FStar.Reflection.V2.Formula.fst(64,4-64,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 166 (Term_constr_id (FStar.Reflection.V2.Formula.Or @x0 @x1)))
    :pattern ((FStar.Reflection.V2.Formula.Or @x0 @x1))
    :qid constructor_distinct_FStar.Reflection.V2.Formula.Or))
  :named constructor_distinct_FStar.Reflection.V2.Formula.Or))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= 152 (Term_constr_id FStar.Reflection.V2.Formula.True_))
  :named constructor_distinct_FStar.Reflection.V2.Formula.True_))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= 103 (Term_constr_id FStar.Reflection.V2.Formula.comparison))
  :named constructor_distinct_FStar.Reflection.V2.Formula.comparison))
; Constructor distinct
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= 146 (Term_constr_id FStar.Reflection.V2.Formula.formula))
  :named constructor_distinct_FStar.Reflection.V2.Formula.formula))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.env; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 113 (Term_constr_id FStar.Stubs.Reflection.Types.env))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.env))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 116 (Term_constr_id FStar.Stubs.Reflection.Types.fv))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.fv))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 301 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mkbv_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mkbv_view))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 285 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 295 (Term_constr_id FStar.Stubs.Reflection.V2.Data.bv_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.bv_view))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 279 (Term_constr_id FStar.Stubs.Reflection.V2.Data.namedv_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.namedv_view))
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
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(63,4-63,7); use=FStar.Reflection.V2.Formula.fst(63,4-63,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.And @x1 @x2)
      FStar.Reflection.V2.Formula.formula)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.And @x1 @x2)
       FStar.Reflection.V2.Formula.formula))
    :qid data_elim_FStar.Reflection.V2.Formula.And))
  :named data_elim_FStar.Reflection.V2.Formula.And))
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(70,4-70,7); use=FStar.Reflection.V2.Formula.fst(70,4-70,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.App @x1 @x2)
      FStar.Reflection.V2.Formula.formula)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.App @x1 @x2)
       FStar.Reflection.V2.Formula.formula))
    :qid data_elim_FStar.Reflection.V2.Formula.App))
  :named data_elim_FStar.Reflection.V2.Formula.App))
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(55,4-55,10); use=FStar.Reflection.V2.Formula.fst(55,4-55,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.BoolEq @x1)
      FStar.Reflection.V2.Formula.comparison)
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.typ)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.BoolEq @x1)
       FStar.Reflection.V2.Formula.comparison))
    :qid data_elim_FStar.Reflection.V2.Formula.BoolEq))
  :named data_elim_FStar.Reflection.V2.Formula.BoolEq))
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(62,4-62,8); use=FStar.Reflection.V2.Formula.fst(62,4-62,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Comp @x1 @x2 @x3)
      FStar.Reflection.V2.Formula.formula)
     (and
      (HasTypeFuel @u0 @x1 FStar.Reflection.V2.Formula.comparison)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x3 FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Comp @x1 @x2 @x3)
       FStar.Reflection.V2.Formula.formula))
    :qid data_elim_FStar.Reflection.V2.Formula.Comp))
  :named data_elim_FStar.Reflection.V2.Formula.Comp))
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(54,4-54,6); use=FStar.Reflection.V2.Formula.fst(54,4-54,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Eq @x1)
      FStar.Reflection.V2.Formula.comparison)
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.typ)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Eq @x1)
       FStar.Reflection.V2.Formula.comparison))
    :qid data_elim_FStar.Reflection.V2.Formula.Eq))
  :named data_elim_FStar.Reflection.V2.Formula.Eq))
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(69,4-69,10); use=FStar.Reflection.V2.Formula.fst(69,4-69,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Exists @x1 @x2 @x3)
      FStar.Reflection.V2.Formula.formula)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.bv)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x3 FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Exists @x1 @x2 @x3)
       FStar.Reflection.V2.Formula.formula))
    :qid data_elim_FStar.Reflection.V2.Formula.Exists))
  :named data_elim_FStar.Reflection.V2.Formula.Exists))
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(72,4-72,6); use=FStar.Reflection.V2.Formula.fst(72,4-72,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.FV @x1)
      FStar.Reflection.V2.Formula.formula)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.FV @x1)
       FStar.Reflection.V2.Formula.formula))
    :qid data_elim_FStar.Reflection.V2.Formula.FV))
  :named data_elim_FStar.Reflection.V2.Formula.FV))
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(68,4-68,10); use=FStar.Reflection.V2.Formula.fst(68,4-68,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Forall @x1 @x2 @x3)
      FStar.Reflection.V2.Formula.formula)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.bv)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x3 FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Forall @x1 @x2 @x3)
       FStar.Reflection.V2.Formula.formula))
    :qid data_elim_FStar.Reflection.V2.Formula.Forall))
  :named data_elim_FStar.Reflection.V2.Formula.Forall))
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(67,4-67,7); use=FStar.Reflection.V2.Formula.fst(67,4-67,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Iff @x1 @x2)
      FStar.Reflection.V2.Formula.formula)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Iff @x1 @x2)
       FStar.Reflection.V2.Formula.formula))
    :qid data_elim_FStar.Reflection.V2.Formula.Iff))
  :named data_elim_FStar.Reflection.V2.Formula.Iff))
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(66,4-66,11); use=FStar.Reflection.V2.Formula.fst(66,4-66,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Implies @x1 @x2)
      FStar.Reflection.V2.Formula.formula)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Implies @x1 @x2)
       FStar.Reflection.V2.Formula.formula))
    :qid data_elim_FStar.Reflection.V2.Formula.Implies))
  :named data_elim_FStar.Reflection.V2.Formula.Implies))
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(73,4-73,10); use=FStar.Reflection.V2.Formula.fst(73,4-73,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.IntLit @x1)
      FStar.Reflection.V2.Formula.formula)
     (HasTypeFuel @u0 @x1 Prims.int))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.IntLit @x1)
       FStar.Reflection.V2.Formula.formula))
    :qid data_elim_FStar.Reflection.V2.Formula.IntLit))
  :named data_elim_FStar.Reflection.V2.Formula.IntLit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(71,4-71,8); use=FStar.Reflection.V2.Formula.fst(71,4-71,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Name @x1)
      FStar.Reflection.V2.Formula.formula)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.namedv))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Name @x1)
       FStar.Reflection.V2.Formula.formula))
    :qid data_elim_FStar.Reflection.V2.Formula.Name))
  :named data_elim_FStar.Reflection.V2.Formula.Name))
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(65,4-65,7); use=FStar.Reflection.V2.Formula.fst(65,4-65,7)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Not @x1)
      FStar.Reflection.V2.Formula.formula)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Not @x1)
       FStar.Reflection.V2.Formula.formula))
    :qid data_elim_FStar.Reflection.V2.Formula.Not))
  :named data_elim_FStar.Reflection.V2.Formula.Not))
; data constructor typing elim
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(64,4-64,6); use=FStar.Reflection.V2.Formula.fst(64,4-64,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Or @x1 @x2)
      FStar.Reflection.V2.Formula.formula)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Or @x1 @x2)
       FStar.Reflection.V2.Formula.formula))
    :qid data_elim_FStar.Reflection.V2.Formula.Or))
  :named data_elim_FStar.Reflection.V2.Formula.Or))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.bv_view)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.typ))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.ppname_t)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.bv_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Mkbv_view))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Mkbv_view))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.namedv_view)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.typ))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.ppname_t)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.namedv_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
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
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(63,4-63,7); use=FStar.Reflection.V2.Formula.fst(63,4-63,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term))
     (HasTypeFuel @u0 (FStar.Reflection.V2.Formula.And @x1 @x2) FStar.Reflection.V2.Formula.formula))
    :pattern
     ((HasTypeFuel @u0 (FStar.Reflection.V2.Formula.And @x1 @x2) FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.And@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.And@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(70,4-70,7); use=FStar.Reflection.V2.Formula.fst(70,4-70,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term))
     (HasTypeFuel @u0 (FStar.Reflection.V2.Formula.App @x1 @x2) FStar.Reflection.V2.Formula.formula))
    :pattern
     ((HasTypeFuel @u0 (FStar.Reflection.V2.Formula.App @x1 @x2) FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.App@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.App@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(55,4-55,10); use=FStar.Reflection.V2.Formula.fst(55,4-55,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.typ))
     (HasTypeFuel
      @u0
      (FStar.Reflection.V2.Formula.BoolEq @x1)
      FStar.Reflection.V2.Formula.comparison))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Reflection.V2.Formula.BoolEq @x1)
       FStar.Reflection.V2.Formula.comparison))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.BoolEq@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.BoolEq@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(62,4-62,8); use=FStar.Reflection.V2.Formula.fst(62,4-62,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Reflection.V2.Formula.comparison)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x3 FStar.Tactics.NamedView.term))
     (HasTypeFuel
      @u0
      (FStar.Reflection.V2.Formula.Comp @x1 @x2 @x3)
      FStar.Reflection.V2.Formula.formula))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Reflection.V2.Formula.Comp @x1 @x2 @x3)
       FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.Comp@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.Comp@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(54,4-54,6); use=FStar.Reflection.V2.Formula.fst(54,4-54,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.typ))
     (HasTypeFuel @u0 (FStar.Reflection.V2.Formula.Eq @x1) FStar.Reflection.V2.Formula.comparison))
    :pattern
     ((HasTypeFuel @u0 (FStar.Reflection.V2.Formula.Eq @x1) FStar.Reflection.V2.Formula.comparison))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.Eq@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.Eq@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(69,4-69,10); use=FStar.Reflection.V2.Formula.fst(69,4-69,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.bv)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x3 FStar.Tactics.NamedView.term))
     (HasTypeFuel
      @u0
      (FStar.Reflection.V2.Formula.Exists @x1 @x2 @x3)
      FStar.Reflection.V2.Formula.formula))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Reflection.V2.Formula.Exists @x1 @x2 @x3)
       FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.Exists@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.Exists@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(72,4-72,6); use=FStar.Reflection.V2.Formula.fst(72,4-72,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
     (HasTypeFuel @u0 (FStar.Reflection.V2.Formula.FV @x1) FStar.Reflection.V2.Formula.formula))
    :pattern
     ((HasTypeFuel @u0 (FStar.Reflection.V2.Formula.FV @x1) FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.FV@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.FV@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(74,4-74,13); use=FStar.Reflection.V2.Formula.fst(74,4-74,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Reflection.V2.Formula.F_Unknown FStar.Reflection.V2.Formula.formula)
    :pattern
     ((HasTypeFuel @u0 FStar.Reflection.V2.Formula.F_Unknown FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.F_Unknown@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.F_Unknown@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(61,4-61,10); use=FStar.Reflection.V2.Formula.fst(61,4-61,10)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Reflection.V2.Formula.False_ FStar.Reflection.V2.Formula.formula)
    :pattern
     ((HasTypeFuel @u0 FStar.Reflection.V2.Formula.False_ FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.False_@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.False_@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(68,4-68,10); use=FStar.Reflection.V2.Formula.fst(68,4-68,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.bv)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x3 FStar.Tactics.NamedView.term))
     (HasTypeFuel
      @u0
      (FStar.Reflection.V2.Formula.Forall @x1 @x2 @x3)
      FStar.Reflection.V2.Formula.formula))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Reflection.V2.Formula.Forall @x1 @x2 @x3)
       FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.Forall@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.Forall@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(56,19-56,21); use=FStar.Reflection.V2.Formula.fst(56,19-56,21)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Reflection.V2.Formula.Ge FStar.Reflection.V2.Formula.comparison)
    :pattern
     ((HasTypeFuel @u0 FStar.Reflection.V2.Formula.Ge FStar.Reflection.V2.Formula.comparison))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.Ge@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.Ge@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(56,14-56,16); use=FStar.Reflection.V2.Formula.fst(56,14-56,16)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Reflection.V2.Formula.Gt FStar.Reflection.V2.Formula.comparison)
    :pattern
     ((HasTypeFuel @u0 FStar.Reflection.V2.Formula.Gt FStar.Reflection.V2.Formula.comparison))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.Gt@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.Gt@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(67,4-67,7); use=FStar.Reflection.V2.Formula.fst(67,4-67,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term))
     (HasTypeFuel @u0 (FStar.Reflection.V2.Formula.Iff @x1 @x2) FStar.Reflection.V2.Formula.formula))
    :pattern
     ((HasTypeFuel @u0 (FStar.Reflection.V2.Formula.Iff @x1 @x2) FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.Iff@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.Iff@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(66,4-66,11); use=FStar.Reflection.V2.Formula.fst(66,4-66,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term))
     (HasTypeFuel
      @u0
      (FStar.Reflection.V2.Formula.Implies @x1 @x2)
      FStar.Reflection.V2.Formula.formula))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Reflection.V2.Formula.Implies @x1 @x2)
       FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.Implies@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.Implies@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(73,4-73,10); use=FStar.Reflection.V2.Formula.fst(73,4-73,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.int)
     (HasTypeFuel @u0 (FStar.Reflection.V2.Formula.IntLit @x1) FStar.Reflection.V2.Formula.formula))
    :pattern
     ((HasTypeFuel @u0 (FStar.Reflection.V2.Formula.IntLit @x1) FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.IntLit@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.IntLit@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(56,9-56,11); use=FStar.Reflection.V2.Formula.fst(56,9-56,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Reflection.V2.Formula.Le FStar.Reflection.V2.Formula.comparison)
    :pattern
     ((HasTypeFuel @u0 FStar.Reflection.V2.Formula.Le FStar.Reflection.V2.Formula.comparison))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.Le@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.Le@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(56,4-56,6); use=FStar.Reflection.V2.Formula.fst(56,4-56,6)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Reflection.V2.Formula.Lt FStar.Reflection.V2.Formula.comparison)
    :pattern
     ((HasTypeFuel @u0 FStar.Reflection.V2.Formula.Lt FStar.Reflection.V2.Formula.comparison))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.Lt@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.Lt@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(71,4-71,8); use=FStar.Reflection.V2.Formula.fst(71,4-71,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.namedv)
     (HasTypeFuel @u0 (FStar.Reflection.V2.Formula.Name @x1) FStar.Reflection.V2.Formula.formula))
    :pattern
     ((HasTypeFuel @u0 (FStar.Reflection.V2.Formula.Name @x1) FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.Name@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.Name@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(65,4-65,7); use=FStar.Reflection.V2.Formula.fst(65,4-65,7)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
     (HasTypeFuel @u0 (FStar.Reflection.V2.Formula.Not @x1) FStar.Reflection.V2.Formula.formula))
    :pattern
     ((HasTypeFuel @u0 (FStar.Reflection.V2.Formula.Not @x1) FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.Not@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.Not@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(64,4-64,6); use=FStar.Reflection.V2.Formula.fst(64,4-64,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term))
     (HasTypeFuel @u0 (FStar.Reflection.V2.Formula.Or @x1 @x2) FStar.Reflection.V2.Formula.formula))
    :pattern
     ((HasTypeFuel @u0 (FStar.Reflection.V2.Formula.Or @x1 @x2) FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.Or@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.Or@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(60,4-60,9); use=FStar.Reflection.V2.Formula.fst(60,4-60,9)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Reflection.V2.Formula.True_ FStar.Reflection.V2.Formula.formula)
    :pattern
     ((HasTypeFuel @u0 FStar.Reflection.V2.Formula.True_ FStar.Reflection.V2.Formula.formula))
    :qid data_typing_intro_FStar.Reflection.V2.Formula.True_@tok))
  :named data_typing_intro_FStar.Reflection.V2.Formula.True_@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.typ))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.ppname_t))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.bv_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.bv_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mkbv_view@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mkbv_view@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.typ))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.ppname_t))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.namedv_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.namedv_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mknamedv_view@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mknamedv_view@tok))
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
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= FStar.Reflection.V2.Formula.F_Unknown@tok FStar.Reflection.V2.Formula.F_Unknown)
  :named equality_tok_FStar.Reflection.V2.Formula.F_Unknown@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= FStar.Reflection.V2.Formula.False_@tok FStar.Reflection.V2.Formula.False_)
  :named equality_tok_FStar.Reflection.V2.Formula.False_@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= FStar.Reflection.V2.Formula.Ge@tok FStar.Reflection.V2.Formula.Ge)
  :named equality_tok_FStar.Reflection.V2.Formula.Ge@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= FStar.Reflection.V2.Formula.Gt@tok FStar.Reflection.V2.Formula.Gt)
  :named equality_tok_FStar.Reflection.V2.Formula.Gt@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= FStar.Reflection.V2.Formula.Le@tok FStar.Reflection.V2.Formula.Le)
  :named equality_tok_FStar.Reflection.V2.Formula.Le@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= FStar.Reflection.V2.Formula.Lt@tok FStar.Reflection.V2.Formula.Lt)
  :named equality_tok_FStar.Reflection.V2.Formula.Lt@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! (= FStar.Reflection.V2.Formula.True_@tok FStar.Reflection.V2.Formula.True_)
  :named equality_tok_FStar.Reflection.V2.Formula.True_@tok))
; Equation for FStar.Tactics.NamedView.bv
;;; Fact-ids: Name FStar.Tactics.NamedView.bv; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.bv FStar.Stubs.Reflection.V2.Data.bv_view)
  :named equation_FStar.Tactics.NamedView.bv))
; Equation for FStar.Tactics.NamedView.namedv
;;; Fact-ids: Name FStar.Tactics.NamedView.namedv; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.namedv FStar.Stubs.Reflection.V2.Data.namedv_view)
  :named equation_FStar.Tactics.NamedView.namedv))
; Equation for FStar.Tactics.NamedView.term
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.term FStar.Stubs.Reflection.Types.term)
  :named equation_FStar.Tactics.NamedView.term))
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
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(53,10-53,20); use=FStar.Reflection.V2.Formula.fst(53,10-53,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Reflection.V2.Formula.comparison)
     (or
      (is-FStar.Reflection.V2.Formula.Eq @x1)
      (is-FStar.Reflection.V2.Formula.BoolEq @x1)
      (is-FStar.Reflection.V2.Formula.Lt @x1)
      (is-FStar.Reflection.V2.Formula.Le @x1)
      (is-FStar.Reflection.V2.Formula.Gt @x1)
      (is-FStar.Reflection.V2.Formula.Ge @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Reflection.V2.Formula.comparison))
    :qid fuel_guarded_inversion_FStar.Reflection.V2.Formula.comparison))
  :named fuel_guarded_inversion_FStar.Reflection.V2.Formula.comparison))
; inversion axiom
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(59,10-59,17); use=FStar.Reflection.V2.Formula.fst(59,10-59,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Reflection.V2.Formula.formula)
     (or
      (is-FStar.Reflection.V2.Formula.True_ @x1)
      (is-FStar.Reflection.V2.Formula.False_ @x1)
      (is-FStar.Reflection.V2.Formula.Comp @x1)
      (is-FStar.Reflection.V2.Formula.And @x1)
      (is-FStar.Reflection.V2.Formula.Or @x1)
      (is-FStar.Reflection.V2.Formula.Not @x1)
      (is-FStar.Reflection.V2.Formula.Implies @x1)
      (is-FStar.Reflection.V2.Formula.Iff @x1)
      (is-FStar.Reflection.V2.Formula.Forall @x1)
      (is-FStar.Reflection.V2.Formula.Exists @x1)
      (is-FStar.Reflection.V2.Formula.App @x1)
      (is-FStar.Reflection.V2.Formula.Name @x1)
      (is-FStar.Reflection.V2.Formula.FV @x1)
      (is-FStar.Reflection.V2.Formula.IntLit @x1)
      (is-FStar.Reflection.V2.Formula.F_Unknown @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Reflection.V2.Formula.formula))
    :qid fuel_guarded_inversion_FStar.Reflection.V2.Formula.formula))
  :named fuel_guarded_inversion_FStar.Reflection.V2.Formula.formula))
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.bv_view)
     (is-FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.bv_view))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.bv_view))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.bv_view))
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.namedv_view)
     (is-FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.namedv_view))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.namedv_view))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.namedv_view))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.env; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.env (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.env))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.fv (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.fv))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.bv; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.bv (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.bv))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.namedv; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.namedv (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.namedv))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.term (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.term))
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
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (HasType FStar.Reflection.V2.Formula.comparison (Tm_type U_zero))
  :named kinding_FStar.Reflection.V2.Formula.comparison@tok))
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! (HasType FStar.Reflection.V2.Formula.formula (Tm_type U_zero))
  :named kinding_FStar.Reflection.V2.Formula.formula@tok))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.bv_view (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.bv_view@tok))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.namedv_view (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.namedv_view@tok))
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
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(63,4-63,7); use=FStar.Reflection.V2.Formula.fst(63,4-63,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Reflection.V2.Formula.And_@_0 (FStar.Reflection.V2.Formula.And @x0 @x1)) @x0)
    :pattern ((FStar.Reflection.V2.Formula.And @x0 @x1))
    :qid projection_inverse_FStar.Reflection.V2.Formula.And_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.And_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(63,4-63,7); use=FStar.Reflection.V2.Formula.fst(63,4-63,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Reflection.V2.Formula.And_@_1 (FStar.Reflection.V2.Formula.And @x0 @x1)) @x1)
    :pattern ((FStar.Reflection.V2.Formula.And @x0 @x1))
    :qid projection_inverse_FStar.Reflection.V2.Formula.And_@_1))
  :named projection_inverse_FStar.Reflection.V2.Formula.And_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(70,4-70,7); use=FStar.Reflection.V2.Formula.fst(70,4-70,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Reflection.V2.Formula.App_@_0 (FStar.Reflection.V2.Formula.App @x0 @x1)) @x0)
    :pattern ((FStar.Reflection.V2.Formula.App @x0 @x1))
    :qid projection_inverse_FStar.Reflection.V2.Formula.App_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.App_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(70,4-70,7); use=FStar.Reflection.V2.Formula.fst(70,4-70,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Reflection.V2.Formula.App_@_1 (FStar.Reflection.V2.Formula.App @x0 @x1)) @x1)
    :pattern ((FStar.Reflection.V2.Formula.App @x0 @x1))
    :qid projection_inverse_FStar.Reflection.V2.Formula.App_@_1))
  :named projection_inverse_FStar.Reflection.V2.Formula.App_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(55,4-55,10); use=FStar.Reflection.V2.Formula.fst(55,4-55,10)
  (forall ((@x0 Term))
   (! (= (FStar.Reflection.V2.Formula.BoolEq_@_0 (FStar.Reflection.V2.Formula.BoolEq @x0)) @x0)
    :pattern ((FStar.Reflection.V2.Formula.BoolEq @x0))
    :qid projection_inverse_FStar.Reflection.V2.Formula.BoolEq_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.BoolEq_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(62,4-62,8); use=FStar.Reflection.V2.Formula.fst(62,4-62,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Reflection.V2.Formula.Comp_@_0 (FStar.Reflection.V2.Formula.Comp @x0 @x1 @x2)) @x0)
    :pattern ((FStar.Reflection.V2.Formula.Comp @x0 @x1 @x2))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Comp_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.Comp_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(62,4-62,8); use=FStar.Reflection.V2.Formula.fst(62,4-62,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Reflection.V2.Formula.Comp_@_1 (FStar.Reflection.V2.Formula.Comp @x0 @x1 @x2)) @x1)
    :pattern ((FStar.Reflection.V2.Formula.Comp @x0 @x1 @x2))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Comp_@_1))
  :named projection_inverse_FStar.Reflection.V2.Formula.Comp_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(62,4-62,8); use=FStar.Reflection.V2.Formula.fst(62,4-62,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Reflection.V2.Formula.Comp_@_2 (FStar.Reflection.V2.Formula.Comp @x0 @x1 @x2)) @x2)
    :pattern ((FStar.Reflection.V2.Formula.Comp @x0 @x1 @x2))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Comp_@_2))
  :named projection_inverse_FStar.Reflection.V2.Formula.Comp_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(54,4-54,6); use=FStar.Reflection.V2.Formula.fst(54,4-54,6)
  (forall ((@x0 Term))
   (! (= (FStar.Reflection.V2.Formula.Eq_@_0 (FStar.Reflection.V2.Formula.Eq @x0)) @x0)
    :pattern ((FStar.Reflection.V2.Formula.Eq @x0))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Eq_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.Eq_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(69,4-69,10); use=FStar.Reflection.V2.Formula.fst(69,4-69,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Reflection.V2.Formula.Exists_@_0 (FStar.Reflection.V2.Formula.Exists @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Reflection.V2.Formula.Exists @x0 @x1 @x2))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Exists_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.Exists_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(69,4-69,10); use=FStar.Reflection.V2.Formula.fst(69,4-69,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Reflection.V2.Formula.Exists_@_1 (FStar.Reflection.V2.Formula.Exists @x0 @x1 @x2))
     @x1)
    :pattern ((FStar.Reflection.V2.Formula.Exists @x0 @x1 @x2))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Exists_@_1))
  :named projection_inverse_FStar.Reflection.V2.Formula.Exists_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(69,4-69,10); use=FStar.Reflection.V2.Formula.fst(69,4-69,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Reflection.V2.Formula.Exists_@_2 (FStar.Reflection.V2.Formula.Exists @x0 @x1 @x2))
     @x2)
    :pattern ((FStar.Reflection.V2.Formula.Exists @x0 @x1 @x2))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Exists_@_2))
  :named projection_inverse_FStar.Reflection.V2.Formula.Exists_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(72,4-72,6); use=FStar.Reflection.V2.Formula.fst(72,4-72,6)
  (forall ((@x0 Term))
   (! (= (FStar.Reflection.V2.Formula.FV_@_0 (FStar.Reflection.V2.Formula.FV @x0)) @x0)
    :pattern ((FStar.Reflection.V2.Formula.FV @x0))
    :qid projection_inverse_FStar.Reflection.V2.Formula.FV_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.FV_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(68,4-68,10); use=FStar.Reflection.V2.Formula.fst(68,4-68,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Reflection.V2.Formula.Forall_@_0 (FStar.Reflection.V2.Formula.Forall @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Reflection.V2.Formula.Forall @x0 @x1 @x2))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Forall_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.Forall_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(68,4-68,10); use=FStar.Reflection.V2.Formula.fst(68,4-68,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Reflection.V2.Formula.Forall_@_1 (FStar.Reflection.V2.Formula.Forall @x0 @x1 @x2))
     @x1)
    :pattern ((FStar.Reflection.V2.Formula.Forall @x0 @x1 @x2))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Forall_@_1))
  :named projection_inverse_FStar.Reflection.V2.Formula.Forall_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(68,4-68,10); use=FStar.Reflection.V2.Formula.fst(68,4-68,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Reflection.V2.Formula.Forall_@_2 (FStar.Reflection.V2.Formula.Forall @x0 @x1 @x2))
     @x2)
    :pattern ((FStar.Reflection.V2.Formula.Forall @x0 @x1 @x2))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Forall_@_2))
  :named projection_inverse_FStar.Reflection.V2.Formula.Forall_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(67,4-67,7); use=FStar.Reflection.V2.Formula.fst(67,4-67,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Reflection.V2.Formula.Iff_@_0 (FStar.Reflection.V2.Formula.Iff @x0 @x1)) @x0)
    :pattern ((FStar.Reflection.V2.Formula.Iff @x0 @x1))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Iff_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.Iff_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(67,4-67,7); use=FStar.Reflection.V2.Formula.fst(67,4-67,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Reflection.V2.Formula.Iff_@_1 (FStar.Reflection.V2.Formula.Iff @x0 @x1)) @x1)
    :pattern ((FStar.Reflection.V2.Formula.Iff @x0 @x1))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Iff_@_1))
  :named projection_inverse_FStar.Reflection.V2.Formula.Iff_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(66,4-66,11); use=FStar.Reflection.V2.Formula.fst(66,4-66,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Reflection.V2.Formula.Implies_@_0 (FStar.Reflection.V2.Formula.Implies @x0 @x1)) @x0)
    :pattern ((FStar.Reflection.V2.Formula.Implies @x0 @x1))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Implies_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.Implies_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(66,4-66,11); use=FStar.Reflection.V2.Formula.fst(66,4-66,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Reflection.V2.Formula.Implies_@_1 (FStar.Reflection.V2.Formula.Implies @x0 @x1)) @x1)
    :pattern ((FStar.Reflection.V2.Formula.Implies @x0 @x1))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Implies_@_1))
  :named projection_inverse_FStar.Reflection.V2.Formula.Implies_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(73,4-73,10); use=FStar.Reflection.V2.Formula.fst(73,4-73,10)
  (forall ((@x0 Term))
   (! (= (FStar.Reflection.V2.Formula.IntLit_@_0 (FStar.Reflection.V2.Formula.IntLit @x0)) @x0)
    :pattern ((FStar.Reflection.V2.Formula.IntLit @x0))
    :qid projection_inverse_FStar.Reflection.V2.Formula.IntLit_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.IntLit_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(71,4-71,8); use=FStar.Reflection.V2.Formula.fst(71,4-71,8)
  (forall ((@x0 Term))
   (! (= (FStar.Reflection.V2.Formula.Name_@_0 (FStar.Reflection.V2.Formula.Name @x0)) @x0)
    :pattern ((FStar.Reflection.V2.Formula.Name @x0))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Name_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.Name_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(65,4-65,7); use=FStar.Reflection.V2.Formula.fst(65,4-65,7)
  (forall ((@x0 Term))
   (! (= (FStar.Reflection.V2.Formula.Not_@_0 (FStar.Reflection.V2.Formula.Not @x0)) @x0)
    :pattern ((FStar.Reflection.V2.Formula.Not @x0))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Not_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.Not_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(64,4-64,6); use=FStar.Reflection.V2.Formula.fst(64,4-64,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Reflection.V2.Formula.Or_@_0 (FStar.Reflection.V2.Formula.Or @x0 @x1)) @x0)
    :pattern ((FStar.Reflection.V2.Formula.Or @x0 @x1))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Or_@_0))
  :named projection_inverse_FStar.Reflection.V2.Formula.Or_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(64,4-64,6); use=FStar.Reflection.V2.Formula.fst(64,4-64,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Reflection.V2.Formula.Or_@_1 (FStar.Reflection.V2.Formula.Or @x0 @x1)) @x1)
    :pattern ((FStar.Reflection.V2.Formula.Or @x0 @x1))
    :qid projection_inverse_FStar.Reflection.V2.Formula.Or_@_1))
  :named projection_inverse_FStar.Reflection.V2.Formula.Or_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mkbv_view_@index
      (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbv_view_@index))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbv_view_@index))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mkbv_view_@ppname
      (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbv_view_@ppname))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbv_view_@ppname))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mkbv_view_@sort
      (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbv_view_@sort))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbv_view_@sort))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq))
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
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(63,4-63,7); use=FStar.Reflection.V2.Formula.fst(63,4-63,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.And @x1 @x2)
      FStar.Reflection.V2.Formula.formula)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Reflection.V2.Formula.And @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Reflection.V2.Formula.And @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.And @x1 @x2)
       FStar.Reflection.V2.Formula.formula))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.And))
  :named subterm_ordering_FStar.Reflection.V2.Formula.And))
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(70,4-70,7); use=FStar.Reflection.V2.Formula.fst(70,4-70,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.App @x1 @x2)
      FStar.Reflection.V2.Formula.formula)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Reflection.V2.Formula.App @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Reflection.V2.Formula.App @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.App @x1 @x2)
       FStar.Reflection.V2.Formula.formula))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.App))
  :named subterm_ordering_FStar.Reflection.V2.Formula.App))
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(55,4-55,10); use=FStar.Reflection.V2.Formula.fst(55,4-55,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.BoolEq @x1)
      FStar.Reflection.V2.Formula.comparison)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Reflection.V2.Formula.BoolEq @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.BoolEq @x1)
       FStar.Reflection.V2.Formula.comparison))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.BoolEq))
  :named subterm_ordering_FStar.Reflection.V2.Formula.BoolEq))
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(62,4-62,8); use=FStar.Reflection.V2.Formula.fst(62,4-62,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Comp @x1 @x2 @x3)
      FStar.Reflection.V2.Formula.formula)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Reflection.V2.Formula.Comp @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Reflection.V2.Formula.Comp @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Reflection.V2.Formula.Comp @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Comp @x1 @x2 @x3)
       FStar.Reflection.V2.Formula.formula))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.Comp))
  :named subterm_ordering_FStar.Reflection.V2.Formula.Comp))
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(54,4-54,6); use=FStar.Reflection.V2.Formula.fst(54,4-54,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Eq @x1)
      FStar.Reflection.V2.Formula.comparison)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Reflection.V2.Formula.Eq @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Eq @x1)
       FStar.Reflection.V2.Formula.comparison))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.Eq))
  :named subterm_ordering_FStar.Reflection.V2.Formula.Eq))
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(69,4-69,10); use=FStar.Reflection.V2.Formula.fst(69,4-69,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Exists @x1 @x2 @x3)
      FStar.Reflection.V2.Formula.formula)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Reflection.V2.Formula.Exists @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Reflection.V2.Formula.Exists @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Reflection.V2.Formula.Exists @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Exists @x1 @x2 @x3)
       FStar.Reflection.V2.Formula.formula))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.Exists))
  :named subterm_ordering_FStar.Reflection.V2.Formula.Exists))
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(72,4-72,6); use=FStar.Reflection.V2.Formula.fst(72,4-72,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.FV @x1)
      FStar.Reflection.V2.Formula.formula)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Reflection.V2.Formula.FV @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.FV @x1)
       FStar.Reflection.V2.Formula.formula))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.FV))
  :named subterm_ordering_FStar.Reflection.V2.Formula.FV))
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(68,4-68,10); use=FStar.Reflection.V2.Formula.fst(68,4-68,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Forall @x1 @x2 @x3)
      FStar.Reflection.V2.Formula.formula)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Reflection.V2.Formula.Forall @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Reflection.V2.Formula.Forall @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Reflection.V2.Formula.Forall @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Forall @x1 @x2 @x3)
       FStar.Reflection.V2.Formula.formula))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.Forall))
  :named subterm_ordering_FStar.Reflection.V2.Formula.Forall))
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(67,4-67,7); use=FStar.Reflection.V2.Formula.fst(67,4-67,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Iff @x1 @x2)
      FStar.Reflection.V2.Formula.formula)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Reflection.V2.Formula.Iff @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Reflection.V2.Formula.Iff @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Iff @x1 @x2)
       FStar.Reflection.V2.Formula.formula))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.Iff))
  :named subterm_ordering_FStar.Reflection.V2.Formula.Iff))
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(66,4-66,11); use=FStar.Reflection.V2.Formula.fst(66,4-66,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Implies @x1 @x2)
      FStar.Reflection.V2.Formula.formula)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Reflection.V2.Formula.Implies @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Reflection.V2.Formula.Implies @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Implies @x1 @x2)
       FStar.Reflection.V2.Formula.formula))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.Implies))
  :named subterm_ordering_FStar.Reflection.V2.Formula.Implies))
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(73,4-73,10); use=FStar.Reflection.V2.Formula.fst(73,4-73,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.IntLit @x1)
      FStar.Reflection.V2.Formula.formula)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Reflection.V2.Formula.IntLit @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.IntLit @x1)
       FStar.Reflection.V2.Formula.formula))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.IntLit))
  :named subterm_ordering_FStar.Reflection.V2.Formula.IntLit))
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(71,4-71,8); use=FStar.Reflection.V2.Formula.fst(71,4-71,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Name @x1)
      FStar.Reflection.V2.Formula.formula)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Reflection.V2.Formula.Name @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Name @x1)
       FStar.Reflection.V2.Formula.formula))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.Name))
  :named subterm_ordering_FStar.Reflection.V2.Formula.Name))
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(65,4-65,7); use=FStar.Reflection.V2.Formula.fst(65,4-65,7)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Not @x1)
      FStar.Reflection.V2.Formula.formula)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Reflection.V2.Formula.Not @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Not @x1)
       FStar.Reflection.V2.Formula.formula))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.Not))
  :named subterm_ordering_FStar.Reflection.V2.Formula.Not))
; subterm ordering
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(64,4-64,6); use=FStar.Reflection.V2.Formula.fst(64,4-64,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Reflection.V2.Formula.Or @x1 @x2)
      FStar.Reflection.V2.Formula.formula)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Reflection.V2.Formula.Or @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Reflection.V2.Formula.Or @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Reflection.V2.Formula.Or @x1 @x2)
       FStar.Reflection.V2.Formula.formula))
    :qid subterm_ordering_FStar.Reflection.V2.Formula.Or))
  :named subterm_ordering_FStar.Reflection.V2.Formula.Or))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.bv_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.bv_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mkbv_view))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mkbv_view))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.namedv_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.namedv_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.env; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.env (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.env))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.fv (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.fv))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.bv; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.bv (Tm_type U_zero)) :named typing_FStar.Tactics.NamedView.bv))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.namedv; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.namedv (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.namedv))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.term (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.term))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! (HasType FStar.Reflection.V2.Formula.F_Unknown@tok FStar.Reflection.V2.Formula.formula)
  :named typing_tok_FStar.Reflection.V2.Formula.F_Unknown@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! (HasType FStar.Reflection.V2.Formula.False_@tok FStar.Reflection.V2.Formula.formula)
  :named typing_tok_FStar.Reflection.V2.Formula.False_@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (HasType FStar.Reflection.V2.Formula.Ge@tok FStar.Reflection.V2.Formula.comparison)
  :named typing_tok_FStar.Reflection.V2.Formula.Ge@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (HasType FStar.Reflection.V2.Formula.Gt@tok FStar.Reflection.V2.Formula.comparison)
  :named typing_tok_FStar.Reflection.V2.Formula.Gt@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (HasType FStar.Reflection.V2.Formula.Le@tok FStar.Reflection.V2.Formula.comparison)
  :named typing_tok_FStar.Reflection.V2.Formula.Le@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Reflection.V2.Formula.comparison; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Eq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.BoolEq; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Lt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Le; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Gt; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Ge; Namespace FStar.Reflection.V2.Formula
(assert
 (! (HasType FStar.Reflection.V2.Formula.Lt@tok FStar.Reflection.V2.Formula.comparison)
  :named typing_tok_FStar.Reflection.V2.Formula.Lt@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Reflection.V2.Formula.formula; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.True_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.False_; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Comp; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.And; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Or; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Not; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Implies; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Iff; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Forall; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Exists; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.App; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.Name; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.FV; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.IntLit; Namespace FStar.Reflection.V2.Formula; Name FStar.Reflection.V2.Formula.F_Unknown; Namespace FStar.Reflection.V2.Formula
(assert
 (! (HasType FStar.Reflection.V2.Formula.True_@tok FStar.Reflection.V2.Formula.formula)
  :named typing_tok_FStar.Reflection.V2.Formula.True_@tok))
(push) ;; push{1
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.V2.Logic.simplify_eq_implication (Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.V2.Logic.simplify_eq_implication@tok () Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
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
 (! ;; def=FStar.Tactics.V2.Logic.fst(131,41-131,45); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Logic_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Logic_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Logic.fst(131,41-131,45); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.V2.Logic.fst(131,41-131,45); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Logic_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Logic_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Logic_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))




; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: FStar.Stubs.Reflection.Types.env) (k: (_: Prims.unit -> Prims.prop)).
;             (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;             (forall (r: FStar.Stubs.Reflection.Types.typ) (k: (_: Prims.unit -> Prims.prop)).
;                 (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                 (forall (r:
;                     FStar.Pervasives.Native.option (FStar.Reflection.V2.Formula.formula &
;                         FStar.Tactics.NamedView.term))
;                     (k: (_: Prims.unit -> Prims.prop)).
;                     (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                     ~(None? r) /\ ~(Some? r) ==> Prims.l_False))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec simplify_eq_implication’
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
      (HasType @x0 Prims.unit)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Logic.fst(132,12-132,19)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 FStar.Stubs.Reflection.Types.env)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7)))
                  ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Logic.fst(133,12-133,20)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 FStar.Stubs.Reflection.Types.typ)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                         ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
                         (forall ((@x7 Term))
                          (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
                           (Valid
                            ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
                            (ApplyTT @x6 @x7))
                           :pattern ((ApplyTT @x6 @x7))
                           :qid @query.10)))
                        ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Logic.fst(134,12-134,41)
                        (forall ((@x7 Term))
                         (! (implies
                           (HasType
                            @x7
                            (FStar.Pervasives.Native.option
                             U_zero
                             (FStar.Pervasives.Native.tuple2
                              U_zero
                              U_zero
                              FStar.Reflection.V2.Formula.formula
                              FStar.Tactics.NamedView.term)))
                           (forall ((@x8 Term))
                            (! (implies
                              (and
                               (HasType @x8 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                               ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
                               (forall ((@x9 Term))
                                (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
                                 (Valid
                                  ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(131,47-142,37)
                                  (ApplyTT @x8 @x9))
                                 :pattern ((ApplyTT @x8 @x9))
                                 :qid @query.13))
                               ;; def=FStar.Tactics.V2.Logic.fst(134,8-134,9); use=FStar.Tactics.V2.Logic.fst(135,10-135,11)
                               (not
                                ;; def=FStar.Tactics.V2.Logic.fst(134,8-134,9); use=FStar.Tactics.V2.Logic.fst(135,10-135,11)
                                (BoxBool_proj_0
                                 (FStar.Pervasives.Native.uu___is_None
                                  U_zero
                                  (FStar.Pervasives.Native.tuple2
                                   U_zero
                                   U_zero
                                   FStar.Reflection.V2.Formula.formula
                                   FStar.Tactics.NamedView.term)
                                  @x7)))
                               ;; def=FStar.Tactics.V2.Logic.fst(134,8-134,9); use=FStar.Tactics.V2.Logic.fst(135,10-135,11)
                               (not
                                ;; def=FStar.Tactics.V2.Logic.fst(134,8-134,9); use=FStar.Tactics.V2.Logic.fst(135,10-135,11)
                                (BoxBool_proj_0
                                 (FStar.Pervasives.Native.uu___is_Some
                                  U_zero
                                  (FStar.Pervasives.Native.tuple2
                                   U_zero
                                   U_zero
                                   FStar.Reflection.V2.Formula.formula
                                   FStar.Tactics.NamedView.term)
                                  @x7))))
                              label_2)
                             :qid @query.12)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.V2.Logic.simplify_eq_implication, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Reflection.V2.Formula.uu___is_App (Term) Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Reflection.V2.Formula.uu___is_App; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(70,4-70,7); use=FStar.Reflection.V2.Formula.fst(70,4-70,7)
  (forall ((@x0 Term))
   (! (=
     (FStar.Reflection.V2.Formula.uu___is_App @x0)
     (BoxBool (is-FStar.Reflection.V2.Formula.App @x0)))
    :pattern ((FStar.Reflection.V2.Formula.uu___is_App @x0))
    :qid disc_equation_FStar.Reflection.V2.Formula.App))
  :named disc_equation_FStar.Reflection.V2.Formula.App))
; free var typing
;;; Fact-ids: Name FStar.Reflection.V2.Formula.uu___is_App; Namespace FStar.Reflection.V2.Formula
(assert
 (! ;; def=FStar.Reflection.V2.Formula.fst(70,4-70,7); use=FStar.Reflection.V2.Formula.fst(70,4-70,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Reflection.V2.Formula.formula)
     (HasType (FStar.Reflection.V2.Formula.uu___is_App @x0) Prims.bool))
    :pattern ((FStar.Reflection.V2.Formula.uu___is_App @x0))
    :qid typing_FStar.Reflection.V2.Formula.uu___is_App))
  :named typing_FStar.Reflection.V2.Formula.uu___is_App))
(push) ;; push{1
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.V2.Logic.unfold_definition_and_simplify_eq (Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.V2.Logic.unfold_definition_and_simplify_eq@tok () Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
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
 (! ;; def=FStar.Tactics.V2.Logic.fst(147,58-147,62); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Logic_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Logic_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Logic.fst(147,58-147,62); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.V2.Logic.fst(147,58-147,62); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Logic_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Logic_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Logic_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))







; Encoding query formula : forall (tm: FStar.Tactics.NamedView.term).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: FStar.Stubs.Reflection.Types.typ) (k: (_: Prims.unit -> Prims.prop)).
;             (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;             (forall (r: FStar.Reflection.V2.Formula.formula) (k: (_: Prims.unit -> Prims.prop)).
;                 (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                 (forall (k: (_: Prims.unit -> Prims.prop)).
;                     (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                     ~(App? r) ==>
;                     (forall (x: FStar.Reflection.V2.Formula.formula)
;                         (k: (_: Prims.unit -> Prims.prop)).
;                         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                         r == x ==>
;                         (forall (k: (_: Prims.unit -> Prims.prop)).
;                             (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                             (forall (r:
;                                 FStar.Pervasives.Native.option (FStar.Reflection.V2.Formula.formula &
;                                     FStar.Tactics.NamedView.term))
;                                 (k: (_: Prims.unit -> Prims.prop)).
;                                 (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                                 ~(None? r) /\ ~(Some? r) ==> Prims.l_False)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec unfold_definition_and_simplify_eq’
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
          (HasType @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Logic.fst(148,12-148,20)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 FStar.Stubs.Reflection.Types.typ)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7)))
                  ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Logic.fst(149,10-149,25)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 FStar.Reflection.V2.Formula.formula)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                         ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                         (forall ((@x7 Term))
                          (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                           (Valid
                            ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                            (ApplyTT @x6 @x7))
                           :pattern ((ApplyTT @x6 @x7))
                           :qid @query.10)))
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                            ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                            (forall ((@x8 Term))
                             (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                              (Valid
                               ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                               (ApplyTT @x7 @x8))
                              :pattern ((ApplyTT @x7 @x8))
                              :qid @query.12))
                            ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                            (not
                             ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                             (BoxBool_proj_0 (FStar.Reflection.V2.Formula.uu___is_App @x5))))
                           ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                           (forall ((@x8 Term))
                            (! (implies
                              (HasType @x8 FStar.Reflection.V2.Formula.formula)
                              (forall ((@x9 Term))
                               (! (implies
                                 (and
                                  (HasType @x9 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                  ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                                  (forall ((@x10 Term))
                                   (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                                    (Valid
                                     ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                                     (ApplyTT @x9 @x10))
                                    :pattern ((ApplyTT @x9 @x10))
                                    :qid @query.15))
                                  ;; def=FStar.Tactics.V2.Logic.fst(149,10-154,7); use=FStar.Tactics.V2.Logic.fst(149,10-154,7)
                                  (= @x5 @x8))
                                 (forall ((@x10 Term))
                                  (! (implies
                                    (and
                                     (HasType @x10 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                     ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                                     (forall ((@x11 Term))
                                      (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                                       (Valid
                                        ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                                        (ApplyTT @x10 @x11))
                                       :pattern ((ApplyTT @x10 @x11))
                                       :qid @query.17)))
                                    ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Logic.fst(155,16-155,45)
                                    (forall ((@x11 Term))
                                     (! (implies
                                       (HasType
                                        @x11
                                        (FStar.Pervasives.Native.option
                                         U_zero
                                         (FStar.Pervasives.Native.tuple2
                                          U_zero
                                          U_zero
                                          FStar.Reflection.V2.Formula.formula
                                          FStar.Tactics.NamedView.term)))
                                       (forall ((@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType @x12 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                                           ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                                           (forall ((@x13 Term))
                                            (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                                             (Valid
                                              ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Logic.fst(147,64-163,11)
                                              (ApplyTT @x12 @x13))
                                             :pattern ((ApplyTT @x12 @x13))
                                             :qid @query.20))
                                           ;; def=FStar.Tactics.V2.Logic.fst(155,12-155,13); use=FStar.Tactics.V2.Logic.fst(156,14-156,15)
                                           (not
                                            ;; def=FStar.Tactics.V2.Logic.fst(155,12-155,13); use=FStar.Tactics.V2.Logic.fst(156,14-156,15)
                                            (BoxBool_proj_0
                                             (FStar.Pervasives.Native.uu___is_None
                                              U_zero
                                              (FStar.Pervasives.Native.tuple2
                                               U_zero
                                               U_zero
                                               FStar.Reflection.V2.Formula.formula
                                               FStar.Tactics.NamedView.term)
                                              @x11)))
                                           ;; def=FStar.Tactics.V2.Logic.fst(155,12-155,13); use=FStar.Tactics.V2.Logic.fst(156,14-156,15)
                                           (not
                                            ;; def=FStar.Tactics.V2.Logic.fst(155,12-155,13); use=FStar.Tactics.V2.Logic.fst(156,14-156,15)
                                            (BoxBool_proj_0
                                             (FStar.Pervasives.Native.uu___is_Some
                                              U_zero
                                              (FStar.Pervasives.Native.tuple2
                                               U_zero
                                               U_zero
                                               FStar.Reflection.V2.Formula.formula
                                               FStar.Tactics.NamedView.term)
                                              @x11))))
                                          label_2)
                                         :qid @query.19)))
                                      :qid @query.18)))
                                   :qid @query.16)))
                                :qid @query.14)))
                             :qid @query.13)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.V2.Logic.unfold_definition_and_simplify_eq, 1)
; STATUS: unsat
