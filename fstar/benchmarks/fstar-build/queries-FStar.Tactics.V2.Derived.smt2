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
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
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
 (and (= (Term_constr_id __@x0) 115) (= __@x0 FStar.Tactics.V2.Derived.Goal_not_trivial)))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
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
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
(push) ;; push{1
; universe local constant
(declare-fun uu___159 () Universe)
; universe local constant
(declare-fun uu___160 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_c99a0c56b5e373ffe308ecdbe38b6c39 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(65,17-65,31); use=FStar.Tactics.V2.Derived.fst(65,17-65,31)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(65,17-65,31); use=FStar.Tactics.V2.Derived.fst(65,17-65,31)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_c99a0c56b5e373ffe308ecdbe38b6c39 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_c99a0c56b5e373ffe308ecdbe38b6c39 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_c99a0c56b5e373ffe308ecdbe38b6c39.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_c99a0c56b5e373ffe308ecdbe38b6c39))
  :named non_total_function_typing_Non_total_Tm_arrow_c99a0c56b5e373ffe308ecdbe38b6c39))
; _: option 'b -> prop
(declare-fun Tm_arrow_87a9556ad7722a7656e443078eabba4e (Universe Term) Term)
; kinding_Tm_arrow_87a9556ad7722a7656e443078eabba4e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(65,55-65,66); use=FStar.Tactics.V2.Derived.fst(66,2-68,24)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
  :named kinding_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(65,55-65,66); use=FStar.Tactics.V2.Derived.fst(66,2-68,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u2 @x3)))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
; interpretation_Tm_arrow_87a9556ad7722a7656e443078eabba4e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(65,55-65,66); use=FStar.Tactics.V2.Derived.fst(66,2-68,24)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u1 @x2))
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(65,55-65,66); use=FStar.Tactics.V2.Derived.fst(66,2-68,24)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Pervasives.Native.option @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_87a9556ad7722a7656e443078eabba4e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_87a9556ad7722a7656e443078eabba4e @u1 @x2)))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_87a9556ad7722a7656e443078eabba4e))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_87a9556ad7722a7656e443078eabba4e))

; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (f: (_: 'a -> FStar.Tactics.Effect.TacRO 'b))
;   (x: FStar.Pervasives.Native.option 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Pervasives.Native.option 'b -> Prims.prop)).
;     (forall (r: FStar.Pervasives.Native.option 'b). p r) ==>
;     (forall (k: (_: FStar.Pervasives.Native.option 'b -> Prims.prop)).
;         (forall (r: FStar.Pervasives.Native.option 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(None? x) /\ ~(Some? x) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let map_optRO’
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
       (HasType @x0 (Tm_type uu___159))
       (HasType @x1 (Tm_type uu___160))
       (HasType @x2 (Non_total_Tm_arrow_c99a0c56b5e373ffe308ecdbe38b6c39 @x0 @x1))
       (HasType @x3 (FStar.Pervasives.Native.option uu___159 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_arrow_87a9556ad7722a7656e443078eabba4e uu___160 @x1))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(66,2-68,24)
          (forall ((@x5 Term))
           (! (implies
             (or label_1 (HasType @x5 (FStar.Pervasives.Native.option uu___160 @x1)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(66,2-68,24)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(66,2-68,24)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(66,2-68,24)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(66,2-68,24)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Tm_arrow_87a9556ad7722a7656e443078eabba4e uu___160 @x1))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(66,2-68,24)
             (forall ((@x6 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(66,2-68,24)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(66,2-68,24)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=FStar.Tactics.V2.Derived.fst(65,34-65,35); use=FStar.Tactics.V2.Derived.fst(66,8-66,9)
             (not
              ;; def=FStar.Tactics.V2.Derived.fst(65,34-65,35); use=FStar.Tactics.V2.Derived.fst(66,8-66,9)
              (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None uu___159 @x0 @x3)))
             ;; def=FStar.Tactics.V2.Derived.fst(65,34-65,35); use=FStar.Tactics.V2.Derived.fst(66,8-66,9)
             (not
              ;; def=FStar.Tactics.V2.Derived.fst(65,34-65,35); use=FStar.Tactics.V2.Derived.fst(66,8-66,9)
              (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some uu___159 @x0 @x3))))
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

; QUERY ID: (FStar.Tactics.V2.Derived.map_optRO, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Stubs.Tactics.Types.goal () Term)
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
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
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
;;; Fact-ids: Name FStar.Stubs.Tactics.Types.goal; Namespace FStar.Stubs.Tactics.Types
(assert
 (! (= 101 (Term_constr_id FStar.Stubs.Tactics.Types.goal))
  :named constructor_distinct_FStar.Stubs.Tactics.Types.goal))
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
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
;;; Fact-ids: Name FStar.Stubs.Tactics.Types.goal; Namespace FStar.Stubs.Tactics.Types
(assert
 (! (HasType FStar.Stubs.Tactics.Types.goal (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Tactics.Types.goal))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
;;; Fact-ids: Name FStar.Stubs.Tactics.Types.goal; Namespace FStar.Stubs.Tactics.Types
(assert
 (! (HasType FStar.Stubs.Tactics.Types.goal (Tm_type U_zero))
  :named typing_FStar.Stubs.Tactics.Types.goal))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: goal -> prop
(declare-fun Tm_arrow_31e35c01b606cc7548079d2d579442df () Term)
; kinding_Tm_arrow_31e35c01b606cc7548079d2d579442df
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_31e35c01b606cc7548079d2d579442df (Tm_type U_zero))
  :named kinding_Tm_arrow_31e35c01b606cc7548079d2d579442df))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(97,23-97,27); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_31e35c01b606cc7548079d2d579442df)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_31e35c01b606cc7548079d2d579442df))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_31e35c01b606cc7548079d2d579442df))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_31e35c01b606cc7548079d2d579442df))
; interpretation_Tm_arrow_31e35c01b606cc7548079d2d579442df
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(97,23-97,27); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_31e35c01b606cc7548079d2d579442df)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(97,23-97,27); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 FStar.Stubs.Tactics.Types.goal)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_31e35c01b606cc7548079d2d579442df.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_31e35c01b606cc7548079d2d579442df))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_31e35c01b606cc7548079d2d579442df))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_31e35c01b606cc7548079d2d579442df))


; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Stubs.Tactics.Types.goal -> Prims.prop)).
;     (forall (r: FStar.Stubs.Tactics.Types.goal). p r) ==>
;     (forall (k: (_: FStar.Stubs.Tactics.Types.goal -> Prims.prop)).
;         (forall (r: FStar.Stubs.Tactics.Types.goal). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: Prims.list FStar.Stubs.Tactics.Types.goal)
;             (k: (_: FStar.Stubs.Tactics.Types.goal -> Prims.prop)).
;             (forall (r: FStar.Stubs.Tactics.Types.goal). {:pattern Prims.guard_free (k r)} k r) ==>
;             ~(Nil? r) /\ ~(Cons? r) ==> Prims.l_False))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let _cur_goal’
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
          (HasType @x1 Tm_arrow_31e35c01b606cc7548079d2d579442df)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 FStar.Stubs.Tactics.Types.goal))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_31e35c01b606cc7548079d2d579442df)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(98,10-98,15)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (Prims.list U_zero FStar.Stubs.Tactics.Types.goal))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_31e35c01b606cc7548079d2d579442df)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(98,4-100,15)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7))
                   ;; def=FStar.Tactics.V2.Derived.fst(98,10-98,18); use=FStar.Tactics.V2.Derived.fst(98,10-98,18)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(98,10-98,18); use=FStar.Tactics.V2.Derived.fst(98,10-98,18)
                    (BoxBool_proj_0 (Prims.uu___is_Nil U_zero FStar.Stubs.Tactics.Types.goal @x3)))
                   ;; def=FStar.Tactics.V2.Derived.fst(98,10-98,18); use=FStar.Tactics.V2.Derived.fst(98,10-98,18)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(98,10-98,18); use=FStar.Tactics.V2.Derived.fst(98,10-98,18)
                    (BoxBool_proj_0 (Prims.uu___is_Cons U_zero FStar.Stubs.Tactics.Types.goal @x3))))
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

; QUERY ID: (FStar.Tactics.V2.Derived._cur_goal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
 (! ;; def=FStar.Tactics.V2.Derived.fst(149,21-149,25); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(149,21-149,25); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(149,21-149,25); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))


; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: Prims.list FStar.Stubs.Tactics.Types.goal) (k: (_: Prims.unit -> Prims.prop)).
;             (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;             ~(Nil? r) /\ ~(Cons? r) ==> Prims.l_False))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let dismiss’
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
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(150,10-150,15)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (Prims.list U_zero FStar.Stubs.Tactics.Types.goal))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(150,4-152,27)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7))
                   ;; def=FStar.Tactics.V2.Derived.fst(150,10-150,18); use=FStar.Tactics.V2.Derived.fst(150,10-150,18)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(150,10-150,18); use=FStar.Tactics.V2.Derived.fst(150,10-150,18)
                    (BoxBool_proj_0 (Prims.uu___is_Nil U_zero FStar.Stubs.Tactics.Types.goal @x3)))
                   ;; def=FStar.Tactics.V2.Derived.fst(150,10-150,18); use=FStar.Tactics.V2.Derived.fst(150,10-150,18)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(150,10-150,18); use=FStar.Tactics.V2.Derived.fst(150,10-150,18)
                    (BoxBool_proj_0 (Prims.uu___is_Cons U_zero FStar.Stubs.Tactics.Types.goal @x3))))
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

; QUERY ID: (FStar.Tactics.V2.Derived.dismiss, 1)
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
 (! ;; def=FStar.Tactics.V2.Derived.fst(155,18-155,22); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(155,18-155,22); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(155,18-155,22); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))



; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: Prims.list FStar.Stubs.Tactics.Types.goal) (k: (_: Prims.unit -> Prims.prop)).
;             (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;             (forall (r: Prims.list FStar.Stubs.Tactics.Types.goal)
;                 (k: (_: Prims.unit -> Prims.prop)).
;                 (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                 ~(Nil? r) /\ ~(Cons? r && Nil? r.tl) /\ ~(Cons? r && Cons? r.tl) ==> Prims.l_False))
;     )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let flip’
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
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(156,13-156,18)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (Prims.list U_zero FStar.Stubs.Tactics.Types.goal))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7)))
                  ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(157,10-157,15)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 (Prims.list U_zero FStar.Stubs.Tactics.Types.goal))
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                         ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
                         (forall ((@x7 Term))
                          (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
                           (Valid
                            ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(155,24-159,42)
                            (ApplyTT @x6 @x7))
                           :pattern ((ApplyTT @x6 @x7))
                           :qid @query.10))
                         ;; def=FStar.Tactics.V2.Derived.fst(157,10-157,18); use=FStar.Tactics.V2.Derived.fst(157,10-157,18)
                         (not
                          ;; def=FStar.Tactics.V2.Derived.fst(157,10-157,18); use=FStar.Tactics.V2.Derived.fst(157,10-157,18)
                          (BoxBool_proj_0
                           (Prims.uu___is_Nil U_zero FStar.Stubs.Tactics.Types.goal @x5)))
                         ;; def=FStar.Tactics.V2.Derived.fst(157,4-159,42); use=FStar.Tactics.V2.Derived.fst(157,4-159,42)
                         (not
                          ;; def=FStar.Tactics.V2.Derived.fst(157,4-159,42); use=FStar.Tactics.V2.Derived.fst(157,4-159,42)
                          (and
                           (BoxBool_proj_0
                            (Prims.uu___is_Cons U_zero FStar.Stubs.Tactics.Types.goal @x5))
                           (BoxBool_proj_0
                            (Prims.uu___is_Nil
                             U_zero
                             FStar.Stubs.Tactics.Types.goal
                             (Prims.__proj__Cons__item__tl U_zero FStar.Stubs.Tactics.Types.goal @x5)))))
                         ;; def=FStar.Tactics.V2.Derived.fst(157,4-159,42); use=FStar.Tactics.V2.Derived.fst(157,4-159,42)
                         (not
                          ;; def=FStar.Tactics.V2.Derived.fst(157,4-159,42); use=FStar.Tactics.V2.Derived.fst(157,4-159,42)
                          (and
                           (BoxBool_proj_0
                            (Prims.uu___is_Cons U_zero FStar.Stubs.Tactics.Types.goal @x5))
                           (BoxBool_proj_0
                            (Prims.uu___is_Cons
                             U_zero
                             FStar.Stubs.Tactics.Types.goal
                             (Prims.__proj__Cons__item__tl U_zero FStar.Stubs.Tactics.Types.goal @x5))))))
                        label_2)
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

; QUERY ID: (FStar.Tactics.V2.Derived.flip, 1)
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
(push) ;; push{1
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
 (! ;; def=FStar.Tactics.V2.Derived.fst(176,17-176,21); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(176,17-176,21); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(176,17-176,21); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))

; _: list goal & list goal -> prop
(declare-fun Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e () Term)
; kinding_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e (Tm_type U_zero))
  :named kinding_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))
; interpretation_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e)
     (and
      ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.Pervasives.Native.tuple2
           U_zero
           U_zero
           (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)
           (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))


; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (k:
;             (
;                   _:
;                     Prims.list FStar.Stubs.Tactics.Types.goal &
;                     Prims.list FStar.Stubs.Tactics.Types.goal
;                 -> Prims.prop)).
;             (forall (r:
;                 Prims.list FStar.Stubs.Tactics.Types.goal &
;                 Prims.list FStar.Stubs.Tactics.Types.goal).
;                 {:pattern Prims.guard_free (k r)}
;                 (forall (k: (_: Prims.unit -> Prims.prop)).
;                     (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;                     ~(Nil? r._1) /\ ~(Cons? r._1) ==> Prims.l_False) ==>
;                 k r) ==>
;             (forall (r: Prims.list FStar.Stubs.Tactics.Types.goal)
;                 (k:
;                 (
;                       _:
;                         Prims.list FStar.Stubs.Tactics.Types.goal &
;                         Prims.list FStar.Stubs.Tactics.Types.goal
;                     -> Prims.prop)).
;                 (forall (r:
;                     Prims.list FStar.Stubs.Tactics.Types.goal &
;                     Prims.list FStar.Stubs.Tactics.Types.goal).
;                     {:pattern Prims.guard_free (k r)}
;                     k r ==> k r) ==>
;                 (forall (r: Prims.list FStar.Stubs.Tactics.Types.goal). k (r, r)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let smt’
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
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e)
                ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                (forall ((@x4 Term))
                 (! (implies
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                       (forall ((@x6 Term))
                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                          (ApplyTT @x5 @x6))
                         :pattern ((ApplyTT @x5 @x6))
                         :qid @query.8))
                       ;; def=FStar.Tactics.V2.Derived.fst(178,6-178,11); use=FStar.Tactics.V2.Derived.fst(178,6-178,11)
                       (not
                        ;; def=FStar.Tactics.V2.Derived.fst(178,6-178,11); use=FStar.Tactics.V2.Derived.fst(178,6-178,11)
                        (BoxBool_proj_0
                         (Prims.uu___is_Nil
                          U_zero
                          FStar.Stubs.Tactics.Types.goal
                          (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                           U_zero
                           U_zero
                           (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)
                           (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)
                           @x4))))
                       ;; def=FStar.Tactics.V2.Derived.fst(179,6-179,16); use=FStar.Tactics.V2.Derived.fst(179,6-179,16)
                       (not
                        ;; def=FStar.Tactics.V2.Derived.fst(179,6-179,16); use=FStar.Tactics.V2.Derived.fst(179,6-179,16)
                        (BoxBool_proj_0
                         (Prims.uu___is_Cons
                          U_zero
                          FStar.Stubs.Tactics.Types.goal
                          (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                           U_zero
                           U_zero
                           (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)
                           (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)
                           @x4)))))
                      label_2)
                     :qid @query.7))
                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                   (Valid
                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                    (ApplyTT @x3 @x4)))
                  :weight 0
                  :pattern ((ApplyTT @x3 @x4))
                  :qid @query.6)))
               ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(177,10-177,15)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 (Prims.list U_zero FStar.Stubs.Tactics.Types.goal))
                  ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e)
                      ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                      (forall ((@x6 Term))
                       (! (implies
                         ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                          (ApplyTT @x3 @x6))
                         ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                          (ApplyTT @x5 @x6)))
                        :weight 0
                        :pattern ((ApplyTT @x5 @x6))
                        :qid @query.11)))
                     ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(177,20-177,29)
                     (forall ((@x6 Term))
                      (! (implies
                        (HasType @x6 (Prims.list U_zero FStar.Stubs.Tactics.Types.goal))
                        ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                        (Valid
                         ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.V2.Derived.fst(177,4-183,11)
                         (ApplyTT
                          @x5
                          (FStar.Pervasives.Native.Mktuple2
                           U_zero
                           U_zero
                           (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)
                           (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)
                           @x4
                           @x6))))
                       :qid @query.12)))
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

; QUERY ID: (FStar.Tactics.V2.Derived.smt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.int () Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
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
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
; free var typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid typing_Prims.op_LessThan))
  :named typing_Prims.op_LessThan))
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
(declare-fun uu___995 () Universe)
; universe local constant
(declare-fun uu___996 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_545a7f0e0f52c4da6983417c1db6b7e8 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(320,24-320,38); use=FStar.Tactics.V2.Derived.fst(320,24-320,38)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(320,24-320,38); use=FStar.Tactics.V2.Derived.fst(320,24-320,38)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_545a7f0e0f52c4da6983417c1db6b7e8 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_545a7f0e0f52c4da6983417c1db6b7e8 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_545a7f0e0f52c4da6983417c1db6b7e8.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_545a7f0e0f52c4da6983417c1db6b7e8))
  :named non_total_function_typing_Non_total_Tm_arrow_545a7f0e0f52c4da6983417c1db6b7e8))
(declare-fun Non_total_Tm_arrow_0483895515cc57c1c89a1042de7f231e (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(320,45-320,59); use=FStar.Tactics.V2.Derived.fst(320,45-320,59)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(320,45-320,59); use=FStar.Tactics.V2.Derived.fst(320,45-320,59)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_0483895515cc57c1c89a1042de7f231e @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0483895515cc57c1c89a1042de7f231e @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0483895515cc57c1c89a1042de7f231e.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0483895515cc57c1c89a1042de7f231e))
  :named non_total_function_typing_Non_total_Tm_arrow_0483895515cc57c1c89a1042de7f231e))
; _: 'a & 'b -> prop
(declare-fun Tm_arrow_437642ec78973ca93c4f52d62f57387c (Universe Universe Term Term) Term)
; kinding_Tm_arrow_437642ec78973ca93c4f52d62f57387c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(320,67-320,76); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_437642ec78973ca93c4f52d62f57387c @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_437642ec78973ca93c4f52d62f57387c @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_437642ec78973ca93c4f52d62f57387c))
  :named kinding_Tm_arrow_437642ec78973ca93c4f52d62f57387c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(320,67-320,76); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_437642ec78973ca93c4f52d62f57387c @u2 @u3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_437642ec78973ca93c4f52d62f57387c @u2 @u3 @x4 @x5)))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_437642ec78973ca93c4f52d62f57387c))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_437642ec78973ca93c4f52d62f57387c))
; interpretation_Tm_arrow_437642ec78973ca93c4f52d62f57387c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(320,67-320,76); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_437642ec78973ca93c4f52d62f57387c @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(320,67-320,76); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
         (HasType (ApplyTT @x0 @x5) Prims.prop))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_437642ec78973ca93c4f52d62f57387c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_437642ec78973ca93c4f52d62f57387c @u1 @u2 @x3 @x4)))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_437642ec78973ca93c4f52d62f57387c))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_437642ec78973ca93c4f52d62f57387c))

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
 (! ;; def=FStar.Tactics.V2.Derived.fst(321,4-322,31); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(321,4-322,31); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(321,4-322,31); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))


; _: list goal & list goal -> prop
(declare-fun Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e () Term)
; kinding_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e (Tm_type U_zero))
  :named kinding_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))
; interpretation_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e)
     (and
      ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.Pervasives.Native.tuple2
           U_zero
           U_zero
           (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)
           (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e))




; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (n: Prims.int)
;   (l: (_: Prims.unit -> FStar.Tactics.Effect.Tac 'a))
;   (r: (_: Prims.unit -> FStar.Tactics.Effect.Tac 'b)).
;   (* - Could not prove post-condition *)
;   forall (p: (_: 'a & 'b -> Prims.prop)).
;     (forall (r: 'a & 'b). p r) ==>
;     (forall (k: (_: 'a & 'b -> Prims.prop)).
;         (forall (r: 'a & 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (k: (_: Prims.unit -> Prims.prop)).
;             (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)}
;                 (forall (k: (_: 'a & 'b -> Prims.prop)).
;                     (forall (r: 'a & 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;                     (forall (k:
;                         (
;                               _:
;                                 Prims.list FStar.Stubs.Tactics.Types.goal &
;                                 Prims.list FStar.Stubs.Tactics.Types.goal
;                             -> Prims.prop)).
;                         (forall (r:
;                             Prims.list FStar.Stubs.Tactics.Types.goal &
;                             Prims.list FStar.Stubs.Tactics.Types.goal).
;                             {:pattern Prims.guard_free (k r)}
;                             (forall (k: (_: 'a & 'b -> Prims.prop)).
;                                 (forall (r: 'a & 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;                                 (forall (x: Prims.list FStar.Stubs.Tactics.Types.goal)
;                                     (x: Prims.list FStar.Stubs.Tactics.Types.goal)
;                                     (k: (_: 'a & 'b -> Prims.prop)).
;                                     (forall (r: 'a & 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;                                     r == (x, x) ==>
;                                     (forall (k: (_: 'a & 'b -> Prims.prop)).
;                                         (forall (r: 'a & 'b). {:pattern Prims.guard_free (k r)} k r) ==>
;                                         n >= 0))) ==>
;                             k r) ==>
;                         (forall (r: Prims.list FStar.Stubs.Tactics.Types.goal)
;                             (k:
;                             (
;                                   _:
;                                     Prims.list FStar.Stubs.Tactics.Types.goal &
;                                     Prims.list FStar.Stubs.Tactics.Types.goal
;                                 -> Prims.prop)).
;                             (forall (r:
;                                 Prims.list FStar.Stubs.Tactics.Types.goal &
;                                 Prims.list FStar.Stubs.Tactics.Types.goal).
;                                 {:pattern Prims.guard_free (k r)}
;                                 k r ==> k r) ==>
;                             (forall (r: Prims.list FStar.Stubs.Tactics.Types.goal). k (r, r))))) ==>
;                 k r) ==>
;             (forall (k: (_: Prims.unit -> Prims.prop)).
;                 (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r ==> k r) ==>
;                 ~(n < 0 = true) ==>
;                 (forall (b: Prims.bool).
;                     n < 0 == b ==> (forall (any_result: Prims.unit). k any_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let divide’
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
       (HasType @x0 (Tm_type uu___995))
       (HasType @x1 (Tm_type uu___996))
       (HasType @x2 Prims.int)
       (HasType @x3 (Non_total_Tm_arrow_545a7f0e0f52c4da6983417c1db6b7e8 @x0))
       (HasType @x4 (Non_total_Tm_arrow_0483895515cc57c1c89a1042de7f231e @x1)))
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_arrow_437642ec78973ca93c4f52d62f57387c uu___995 uu___996 @x0 @x1))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
          (forall ((@x6 Term))
           (! (implies
             (or label_1 (HasType @x6 (FStar.Pervasives.Native.tuple2 uu___995 uu___996 @x0 @x1)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (Tm_arrow_437642ec78973ca93c4f52d62f57387c uu___995 uu___996 @x0 @x1))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
             (forall ((@x7 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                (ApplyTT @x6 @x7))
               :pattern ((ApplyTT @x6 @x7))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                (forall ((@x8 Term))
                 (! (implies
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType
                        @x9
                        (Tm_arrow_437642ec78973ca93c4f52d62f57387c uu___995 uu___996 @x0 @x1))
                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                       (forall ((@x10 Term))
                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                          (ApplyTT @x9 @x10))
                         :pattern ((ApplyTT @x9 @x10))
                         :qid @query.8)))
                      ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType @x10 Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e)
                          ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                          (forall ((@x11 Term))
                           (! (implies
                             (forall ((@x12 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x12
                                  (Tm_arrow_437642ec78973ca93c4f52d62f57387c
                                   uu___995
                                   uu___996
                                   @x0
                                   @x1))
                                 ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                 (forall ((@x13 Term))
                                  (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                   (Valid
                                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                    (ApplyTT @x12 @x13))
                                   :pattern ((ApplyTT @x12 @x13))
                                   :qid @query.12)))
                                ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                (forall ((@x13 Term))
                                 (! (implies
                                   (HasType @x13 (Prims.list U_zero FStar.Stubs.Tactics.Types.goal))
                                   ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                   (forall ((@x14 Term))
                                    (! (implies
                                      (HasType
                                       @x14
                                       (Prims.list U_zero FStar.Stubs.Tactics.Types.goal))
                                      (forall ((@x15 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x15
                                           (Tm_arrow_437642ec78973ca93c4f52d62f57387c
                                            uu___995
                                            uu___996
                                            @x0
                                            @x1))
                                          ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                          (forall ((@x16 Term))
                                           (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                            (Valid
                                             ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                             (ApplyTT @x15 @x16))
                                            :pattern ((ApplyTT @x15 @x16))
                                            :qid @query.16))
                                          ;; def=FStar.Tactics.V2.Derived.fst(323,8-323,15); use=FStar.Tactics.V2.Derived.fst(323,8-323,15)
                                          (=
                                           @x11
                                           (FStar.Pervasives.Native.Mktuple2
                                            U_zero
                                            U_zero
                                            (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)
                                            (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)
                                            @x13
                                            @x14)))
                                         (forall ((@x16 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x16
                                              (Tm_arrow_437642ec78973ca93c4f52d62f57387c
                                               uu___995
                                               uu___996
                                               @x0
                                               @x1))
                                             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                             (forall ((@x17 Term))
                                              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                               (Valid
                                                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                                (ApplyTT @x16 @x17))
                                               :pattern ((ApplyTT @x16 @x17))
                                               :qid @query.18)))
                                            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.V2.Derived.fst(324,41-324,42)
                                            (or
                                             label_2
                                             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.V2.Derived.fst(324,41-324,42)
                                             (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                                           :qid @query.17)))
                                        :qid @query.15)))
                                     :qid @query.14)))
                                  :qid @query.13)))
                               :qid @query.11))
                             ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                             (Valid
                              ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                              (ApplyTT @x10 @x11)))
                            :weight 0
                            :pattern ((ApplyTT @x10 @x11))
                            :qid @query.10)))
                         ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(323,18-323,23)
                         (forall ((@x11 Term))
                          (! (implies
                            (HasType @x11 (Prims.list U_zero FStar.Stubs.Tactics.Types.goal))
                            ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                            (forall ((@x12 Term))
                             (! (implies
                               (and
                                (HasType @x12 Tm_arrow_e9d6825507a52be35fb7f0c0f033b91e)
                                ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                (forall ((@x13 Term))
                                 (! (implies
                                   ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                   (Valid
                                    ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                    (ApplyTT @x10 @x13))
                                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                   (Valid
                                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                    (ApplyTT @x12 @x13)))
                                  :weight 0
                                  :pattern ((ApplyTT @x12 @x13))
                                  :qid @query.21)))
                               ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(323,28-323,37)
                               (forall ((@x13 Term))
                                (! (implies
                                  (HasType @x13 (Prims.list U_zero FStar.Stubs.Tactics.Types.goal))
                                  ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                  (Valid
                                   ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                                   (ApplyTT
                                    @x12
                                    (FStar.Pervasives.Native.Mktuple2
                                     U_zero
                                     U_zero
                                     (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)
                                     (Prims.list U_zero FStar.Stubs.Tactics.Types.goal)
                                     @x11
                                     @x13))))
                                 :qid @query.22)))
                              :qid @query.20)))
                           :qid @query.19)))
                        :qid @query.9)))
                     :qid @query.7))
                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                   (Valid
                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                    (ApplyTT @x7 @x8)))
                  :weight 0
                  :pattern ((ApplyTT @x7 @x8))
                  :qid @query.6)))
               ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                   ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                   (forall ((@x9 Term))
                    (! (implies
                      ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                      (Valid
                       ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                       (ApplyTT @x7 @x9))
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                      (Valid
                       ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                       (ApplyTT @x8 @x9)))
                     :weight 0
                     :pattern ((ApplyTT @x8 @x9))
                     :qid @query.24))
                   ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                   (not
                    ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                    (= (Prims.op_LessThan @x2 (BoxInt 0)) (BoxBool true))))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 Prims.bool)
                      ;; def=FStar.Tactics.V2.Derived.fst(321,4-322,31); use=FStar.Tactics.V2.Derived.fst(321,4-322,31)
                      (= (Prims.op_LessThan @x2 (BoxInt 0)) @x9))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                     (forall ((@x10 Term))
                      (! (implies
                        (HasType @x10 Prims.unit)
                        ;; def=FStar.Tactics.Effect.fsti(134,24-134,27); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                        (Valid
                         ;; def=FStar.Tactics.Effect.fsti(134,24-134,27); use=FStar.Tactics.V2.Derived.fst(321,4-335,10)
                         (ApplyTT @x8 @x10)))
                       :qid @query.26)))
                    :qid @query.25)))
                 :qid @query.23)))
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

; QUERY ID: (FStar.Tactics.V2.Derived.divide, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b () Term)
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.with_tactic; Namespace FStar.Tactics.Effect
(assert
 (! (HasType Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b (Tm_type U_unknown))
  :named non_total_function_typing_Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b))
(push) ;; push{1
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.V2.Derived.iseq (Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.V2.Derived.iseq@tok () Term)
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
 (! ;; def=FStar.Tactics.V2.Derived.fst(337,50-337,54); use=FStar.Tactics.V2.Derived.fst(338,4-340,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(337,50-337,54); use=FStar.Tactics.V2.Derived.fst(338,4-340,17)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(337,50-337,54); use=FStar.Tactics.V2.Derived.fst(338,4-340,17)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))



; Encoding query formula : forall (ts: Prims.list (_: Prims.unit -> FStar.Tactics.Effect.Tac Prims.unit)).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Cons? ts) /\ ~(Nil? ts) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec iseq’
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
      (HasType @x0 (Prims.list U_zero Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b))
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(338,4-340,17)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(338,4-340,17)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(338,4-340,17)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(338,4-340,17)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(338,4-340,17)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(338,4-340,17)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(338,4-340,17)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(338,4-340,17)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4))
             ;; def=FStar.Tactics.V2.Derived.fst(337,14-337,16); use=FStar.Tactics.V2.Derived.fst(338,10-338,12)
             (not
              ;; def=FStar.Tactics.V2.Derived.fst(337,14-337,16); use=FStar.Tactics.V2.Derived.fst(338,10-338,12)
              (BoxBool_proj_0
               (Prims.uu___is_Cons U_zero Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b @x0)))
             ;; def=FStar.Tactics.V2.Derived.fst(337,14-337,16); use=FStar.Tactics.V2.Derived.fst(338,10-338,12)
             (not
              ;; def=FStar.Tactics.V2.Derived.fst(337,14-337,16); use=FStar.Tactics.V2.Derived.fst(338,10-338,12)
              (BoxBool_proj_0
               (Prims.uu___is_Nil U_zero Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b @x0))))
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

; QUERY ID: (FStar.Tactics.V2.Derived.iseq, 1)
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
(declare-fun uu___503 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_d17554c66b3034f22619ba8ce949976c (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(344,15-344,29); use=FStar.Tactics.V2.Derived.fst(344,15-344,29)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(344,15-344,29); use=FStar.Tactics.V2.Derived.fst(344,15-344,29)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_d17554c66b3034f22619ba8ce949976c @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_d17554c66b3034f22619ba8ce949976c @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_d17554c66b3034f22619ba8ce949976c.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_d17554c66b3034f22619ba8ce949976c))
  :named non_total_function_typing_Non_total_Tm_arrow_d17554c66b3034f22619ba8ce949976c))



; Encoding query formula : forall ('a: Type) (t: (_: Prims.unit -> FStar.Tactics.Effect.Tac 'a)).
;   (* - Could not prove post-condition *)
;   forall (p: (_: 'a -> Prims.prop)).
;     (forall (r: 'a). p r) ==>
;     (forall (k: (_: 'a -> Prims.prop)).
;         (forall (r: 'a). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: Prims.list FStar.Stubs.Tactics.Types.goal) (k: (_: 'a -> Prims.prop)).
;             (forall (r: 'a). {:pattern Prims.guard_free (k r)} k r) ==>
;             ~(Nil? r) /\ ~(Cons? r) ==> Prims.l_False))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let focus’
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
       (HasType @x0 (Tm_type uu___503))
       (HasType @x1 (Non_total_Tm_arrow_d17554c66b3034f22619ba8ce949976c @x0)))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___503))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(345,4-352,9)
          (forall ((@x3 Term))
           (! (implies
             (or label_1 (HasType @x3 @x0))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(345,4-352,9)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(345,4-352,9)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(345,4-352,9)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(345,4-352,9)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___503))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(345,4-352,9)
             (forall ((@x4 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(345,4-352,9)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(345,4-352,9)
                (ApplyTT @x3 @x4))
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(345,10-345,15)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (Prims.list U_zero FStar.Stubs.Tactics.Types.goal))
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___503))
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(345,4-352,9)
                   (forall ((@x6 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(345,4-352,9)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(345,4-352,9)
                      (ApplyTT @x5 @x6))
                     :pattern ((ApplyTT @x5 @x6))
                     :qid @query.7))
                   ;; def=FStar.Tactics.V2.Derived.fst(345,10-345,18); use=FStar.Tactics.V2.Derived.fst(345,10-345,18)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(345,10-345,18); use=FStar.Tactics.V2.Derived.fst(345,10-345,18)
                    (BoxBool_proj_0 (Prims.uu___is_Nil U_zero FStar.Stubs.Tactics.Types.goal @x4)))
                   ;; def=FStar.Tactics.V2.Derived.fst(345,10-345,18); use=FStar.Tactics.V2.Derived.fst(345,10-345,18)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(345,10-345,18); use=FStar.Tactics.V2.Derived.fst(345,10-345,18)
                    (BoxBool_proj_0 (Prims.uu___is_Cons U_zero FStar.Stubs.Tactics.Types.goal @x4))))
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

; QUERY ID: (FStar.Tactics.V2.Derived.focus, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___394 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.V2.Derived.mapAll (Universe Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.V2.Derived.mapAll@tok (Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_7e7103dda9575f21d0ec854feb20e106 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(357,20-357,34); use=FStar.Tactics.V2.Derived.fst(357,20-357,34)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(357,20-357,34); use=FStar.Tactics.V2.Derived.fst(357,20-357,34)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_7e7103dda9575f21d0ec854feb20e106 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_7e7103dda9575f21d0ec854feb20e106 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_7e7103dda9575f21d0ec854feb20e106.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_7e7103dda9575f21d0ec854feb20e106))
  :named non_total_function_typing_Non_total_Tm_arrow_7e7103dda9575f21d0ec854feb20e106))
; _: list 'a -> prop
(declare-fun Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 (Universe Term) Term)
; kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(357,42-357,51); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(357,42-357,51); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3)))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(357,42-357,51); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2))
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(357,42-357,51); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.list @u1 @x2)) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2)))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))


; Encoding query formula : forall ('a: Type) (t: (_: Prims.unit -> FStar.Tactics.Effect.Tac 'a)).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.list 'a -> Prims.prop)).
;     (forall (r: Prims.list 'a). p r) ==>
;     (forall (k: (_: Prims.list 'a -> Prims.prop)).
;         (forall (r: Prims.list 'a). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: Prims.list FStar.Stubs.Tactics.Types.goal)
;             (k: (_: Prims.list 'a -> Prims.prop)).
;             (forall (r: Prims.list 'a). {:pattern Prims.guard_free (k r)} k r) ==>
;             ~(Nil? r) /\ ~(Cons? r) ==> Prims.l_False))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec mapAll’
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
       (HasType @x0 (Tm_type uu___394))
       (HasType @x1 (Non_total_Tm_arrow_7e7103dda9575f21d0ec854feb20e106 @x0)))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___394 @x0))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
          (forall ((@x3 Term))
           (! (implies
             (or label_1 (HasType @x3 (Prims.list uu___394 @x0)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___394 @x0))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
             (forall ((@x4 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
                (ApplyTT @x3 @x4))
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(358,10-358,15)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (Prims.list U_zero FStar.Stubs.Tactics.Types.goal))
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___394 @x0))
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
                   (forall ((@x6 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(358,4-360,66)
                      (ApplyTT @x5 @x6))
                     :pattern ((ApplyTT @x5 @x6))
                     :qid @query.7))
                   ;; def=FStar.Tactics.V2.Derived.fst(358,10-358,18); use=FStar.Tactics.V2.Derived.fst(358,10-358,18)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(358,10-358,18); use=FStar.Tactics.V2.Derived.fst(358,10-358,18)
                    (BoxBool_proj_0 (Prims.uu___is_Nil U_zero FStar.Stubs.Tactics.Types.goal @x4)))
                   ;; def=FStar.Tactics.V2.Derived.fst(358,10-358,18); use=FStar.Tactics.V2.Derived.fst(358,10-358,18)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(358,10-358,18); use=FStar.Tactics.V2.Derived.fst(358,10-358,18)
                    (BoxBool_proj_0 (Prims.uu___is_Cons U_zero FStar.Stubs.Tactics.Types.goal @x4))))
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

; QUERY ID: (FStar.Tactics.V2.Derived.mapAll, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.V2.Derived.iterAll (Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.V2.Derived.iterAll@tok () Term)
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
 (! ;; def=FStar.Tactics.V2.Derived.fst(362,45-362,49); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(362,45-362,49); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(362,45-362,49); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))


; Encoding query formula : forall (t: (_: Prims.unit -> FStar.Tactics.Effect.Tac Prims.unit)).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: Prims.list FStar.Stubs.Tactics.Types.goal) (k: (_: Prims.unit -> Prims.prop)).
;             (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;             ~(Nil? r) /\ ~(Cons? r) ==> Prims.l_False))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec iterAll’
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
      (HasType @x0 Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(364,10-364,15)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (Prims.list U_zero FStar.Stubs.Tactics.Types.goal))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(364,4-366,60)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7))
                   ;; def=FStar.Tactics.V2.Derived.fst(364,10-364,18); use=FStar.Tactics.V2.Derived.fst(364,10-364,18)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(364,10-364,18); use=FStar.Tactics.V2.Derived.fst(364,10-364,18)
                    (BoxBool_proj_0 (Prims.uu___is_Nil U_zero FStar.Stubs.Tactics.Types.goal @x3)))
                   ;; def=FStar.Tactics.V2.Derived.fst(364,10-364,18); use=FStar.Tactics.V2.Derived.fst(364,10-364,18)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(364,10-364,18); use=FStar.Tactics.V2.Derived.fst(364,10-364,18)
                    (BoxBool_proj_0 (Prims.uu___is_Cons U_zero FStar.Stubs.Tactics.Types.goal @x3))))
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

; QUERY ID: (FStar.Tactics.V2.Derived.iterAll, 1)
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
(declare-fun FStar.Stubs.Reflection.Types.term () Term)
(declare-fun FStar.Stubs.Reflection.Types.typ () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view (Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.namedv_view () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.ppname_t () Term)
(declare-fun FStar.Tactics.NamedView.namedv () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.string () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_7e75d739e79b03c778243bc861740e44 (Universe Term Term) Term)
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 285 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 279 (Term_constr_id FStar.Stubs.Reflection.V2.Data.namedv_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.namedv_view))
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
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
; Equation for FStar.Tactics.NamedView.namedv
;;; Fact-ids: Name FStar.Tactics.NamedView.namedv; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.namedv FStar.Stubs.Reflection.V2.Data.namedv_view)
  :named equation_FStar.Tactics.NamedView.namedv))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.namedv; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.namedv (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.namedv))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.namedv_view (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.namedv_view@tok))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.namedv; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.namedv (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.namedv))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: namedv -> prop
(declare-fun Tm_arrow_f10febc2234c0134f3a556ba60a33a6e () Term)
; kinding_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_f10febc2234c0134f3a556ba60a33a6e (Tm_type U_zero))
  :named kinding_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(404,40-404,46); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))
; interpretation_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(404,40-404,46); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(404,40-404,46); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 FStar.Tactics.NamedView.namedv)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))


; Encoding query formula : forall (s: Prims.string).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Tactics.NamedView.namedv -> Prims.prop)).
;     (forall (r: FStar.Tactics.NamedView.namedv). p r) ==>
;     (forall (k: (_: FStar.Tactics.NamedView.namedv -> Prims.prop)).
;         (forall (r: FStar.Tactics.NamedView.namedv). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: Prims.nat) (k: (_: FStar.Tactics.NamedView.namedv -> Prims.prop)).
;             (forall (r: FStar.Tactics.NamedView.namedv). {:pattern Prims.guard_free (k r)} k r) ==>
;             FStar.Sealed.Inhabited.is_sealed (FStar.Sealed.seal s)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fresh_namedv_named’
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
      (HasType @x0 Prims.string)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 FStar.Tactics.NamedView.namedv))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(405,10-405,15)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 Prims.nat)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(404,48-410,4)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7)))
                  ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(407,13-407,19)
                  (or
                   label_2
                   ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(407,13-407,19)
                   (Valid
                    ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(407,13-407,19)
                    (FStar.Sealed.Inhabited.is_sealed
                     U_zero
                     Prims.string
                     (BoxString (FString_const 0))
                     (FStar.Sealed.seal U_zero Prims.string @x0)))))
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

; QUERY ID: (FStar.Tactics.V2.Derived.fresh_namedv_named, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.strcat (Term Term) Term)
(declare-fun Prims.string_of_int (Term) Term)
; free var typing
;;; Fact-ids: Name Prims.strcat; Namespace Prims
(assert
 (! ;; def=Prims.fst(571,4-571,10); use=Prims.fst(571,4-571,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.string) (HasType @x1 Prims.string))
     (HasType (Prims.strcat @x0 @x1) Prims.string))
    :pattern ((Prims.strcat @x0 @x1))
    :qid typing_Prims.strcat))
  :named typing_Prims.strcat))
; free var typing
;;; Fact-ids: Name Prims.string_of_int; Namespace Prims
(assert
 (! ;; def=Prims.fst(689,4-689,17); use=Prims.fst(689,4-689,17)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.string_of_int @x0) Prims.string))
    :pattern ((Prims.string_of_int @x0))
    :qid typing_Prims.string_of_int))
  :named typing_Prims.string_of_int))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: namedv -> prop
(declare-fun Tm_arrow_f10febc2234c0134f3a556ba60a33a6e () Term)
; kinding_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_f10febc2234c0134f3a556ba60a33a6e (Tm_type U_zero))
  :named kinding_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(414,26-414,32); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))
; interpretation_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(414,26-414,32); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(414,26-414,32); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 FStar.Tactics.NamedView.namedv)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_f10febc2234c0134f3a556ba60a33a6e))


; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Tactics.NamedView.namedv -> Prims.prop)).
;     (forall (r: FStar.Tactics.NamedView.namedv). p r) ==>
;     (forall (k: (_: FStar.Tactics.NamedView.namedv -> Prims.prop)).
;         (forall (r: FStar.Tactics.NamedView.namedv). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: Prims.nat) (k: (_: FStar.Tactics.NamedView.namedv -> Prims.prop)).
;             (forall (r: FStar.Tactics.NamedView.namedv). {:pattern Prims.guard_free (k r)} k r) ==>
;             FStar.Sealed.Inhabited.is_sealed (FStar.Sealed.seal (Prims.strcat "x"
;                       (Prims.string_of_int r)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fresh_namedv’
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
          (HasType @x1 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 FStar.Tactics.NamedView.namedv))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(415,10-415,15)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 Prims.nat)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_f10febc2234c0134f3a556ba60a33a6e)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(414,34-420,4)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7)))
                  ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(417,13-417,41)
                  (or
                   label_2
                   ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(417,13-417,41)
                   (Valid
                    ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(417,13-417,41)
                    (FStar.Sealed.Inhabited.is_sealed
                     U_zero
                     Prims.string
                     (BoxString (FString_const 0))
                     (FStar.Sealed.seal
                      U_zero
                      Prims.string
                      (Prims.strcat (BoxString (FString_const 1)) (Prims.string_of_int @x3)))))))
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

; QUERY ID: (FStar.Tactics.V2.Derived.fresh_namedv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit (Term) Term)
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
(declare-fun FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs (Term) Term)
(declare-fun FStar.Tactics.NamedView.__proj__Mkbinder__item__qual (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.binder () Term)
(declare-fun FStar.Tactics.NamedView.is_simple_binder (Term) Term)
(declare-fun FStar.Tactics.NamedView.simple_binder () Term)
(declare-fun FStar.Tactics.NamedView.term () Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Tm_refine_b26ca2aff6a22929fb21b63f378a437f () Term)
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
; Equation for FStar.Tactics.NamedView.is_simple_binder
;;; Fact-ids: Name FStar.Tactics.NamedView.is_simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(48,4-48,20); use=FStar.Tactics.NamedView.fsti(48,4-48,20)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.is_simple_binder @x0)
     (Prims.l_and
      (Prims.b2t
       (FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit
        (FStar.Tactics.NamedView.__proj__Mkbinder__item__qual @x0)))
      (Prims.b2t
       (Prims.uu___is_Nil
        U_zero
        FStar.Tactics.NamedView.term
        (FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs @x0)))))
    :pattern ((FStar.Tactics.NamedView.is_simple_binder @x0))
    :qid defn_equation_FStar.Tactics.NamedView.is_simple_binder))
  :named defn_equation_FStar.Tactics.NamedView.is_simple_binder))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14); use=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Q_Explicit @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Q_Explicit))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Q_Explicit))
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
; Equation for FStar.Tactics.NamedView.is_simple_binder
;;; Fact-ids: Name FStar.Tactics.NamedView.is_simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(48,4-48,20); use=FStar.Tactics.NamedView.fsti(48,4-48,20)
  (forall ((@x0 Term))
   (! (=
     (Valid (FStar.Tactics.NamedView.is_simple_binder @x0))
     ;; def=FStar.Tactics.NamedView.fsti(48,34-48,68); use=FStar.Tactics.NamedView.fsti(48,34-48,68)
     (and
      ;; def=FStar.Tactics.NamedView.fsti(48,34-48,52); use=FStar.Tactics.NamedView.fsti(48,34-48,52)
      (BoxBool_proj_0
       (FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit
        (FStar.Tactics.NamedView.__proj__Mkbinder__item__qual @x0)))
      ;; def=FStar.Tactics.NamedView.fsti(48,56-48,68); use=FStar.Tactics.NamedView.fsti(48,56-48,68)
      (BoxBool_proj_0
       (Prims.uu___is_Nil
        U_zero
        FStar.Tactics.NamedView.term
        (FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs @x0)))))
    :pattern ((FStar.Tactics.NamedView.is_simple_binder @x0))
    :qid equation_FStar.Tactics.NamedView.is_simple_binder))
  :named equation_FStar.Tactics.NamedView.is_simple_binder))
; Equation for FStar.Tactics.NamedView.simple_binder
;;; Fact-ids: Name FStar.Tactics.NamedView.simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.simple_binder Tm_refine_b26ca2aff6a22929fb21b63f378a437f)
  :named equation_FStar.Tactics.NamedView.simple_binder))
; Equation for FStar.Tactics.NamedView.term
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.term FStar.Stubs.Reflection.Types.term)
  :named equation_FStar.Tactics.NamedView.term))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.simple_binder (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.simple_binder))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.term (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.term))
; haseq for Tm_refine_b26ca2aff6a22929fb21b63f378a437f
;;; Fact-ids: Name FStar.Tactics.NamedView.simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b26ca2aff6a22929fb21b63f378a437f))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.binder)))
  :named haseqTm_refine_b26ca2aff6a22929fb21b63f378a437f))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.aqualv (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.aqualv@tok))
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.binder (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.binder@tok))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Projector equation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(44,2-44,7); use=FStar.Tactics.NamedView.fsti(44,2-44,7)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs @x0)
     (FStar.Tactics.NamedView.Mkbinder_@attrs @x0))
    :pattern ((FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs @x0))
    :qid proj_equation_FStar.Tactics.NamedView.Mkbinder_@attrs))
  :named proj_equation_FStar.Tactics.NamedView.Mkbinder_@attrs))
; Projector equation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Mkbinder__item__qual; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(43,2-43,6); use=FStar.Tactics.NamedView.fsti(43,2-43,6)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.__proj__Mkbinder__item__qual @x0)
     (FStar.Tactics.NamedView.Mkbinder_@qual @x0))
    :pattern ((FStar.Tactics.NamedView.__proj__Mkbinder__item__qual @x0))
    :qid proj_equation_FStar.Tactics.NamedView.Mkbinder_@qual))
  :named proj_equation_FStar.Tactics.NamedView.Mkbinder_@qual))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(49,21-49,49); use=FStar.Tactics.NamedView.fsti(49,21-49,49)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b26ca2aff6a22929fb21b63f378a437f)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.binder)
      ;; def=FStar.Tactics.NamedView.fsti(49,30-49,48); use=FStar.Tactics.NamedView.fsti(49,30-49,48)
      (Valid
       ;; def=FStar.Tactics.NamedView.fsti(49,30-49,48); use=FStar.Tactics.NamedView.fsti(49,30-49,48)
       (FStar.Tactics.NamedView.is_simple_binder @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b26ca2aff6a22929fb21b63f378a437f))
    :qid refinement_interpretation_Tm_refine_b26ca2aff6a22929fb21b63f378a437f))
  :named refinement_interpretation_Tm_refine_b26ca2aff6a22929fb21b63f378a437f))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_b26ca2aff6a22929fb21b63f378a437f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b26ca2aff6a22929fb21b63f378a437f))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14); use=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.aqualv)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(44,2-44,7); use=FStar.Tactics.NamedView.fsti(44,2-44,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.binder)
     (HasType
      (FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs @x0)
      (Prims.list U_zero FStar.Tactics.NamedView.term)))
    :pattern ((FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs @x0))
    :qid typing_FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs))
  :named typing_FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Mkbinder__item__qual; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(43,2-43,6); use=FStar.Tactics.NamedView.fsti(43,2-43,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.binder)
     (HasType
      (FStar.Tactics.NamedView.__proj__Mkbinder__item__qual @x0)
      FStar.Stubs.Reflection.V2.Data.aqualv))
    :pattern ((FStar.Tactics.NamedView.__proj__Mkbinder__item__qual @x0))
    :qid typing_FStar.Tactics.NamedView.__proj__Mkbinder__item__qual))
  :named typing_FStar.Tactics.NamedView.__proj__Mkbinder__item__qual))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.is_simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(48,4-48,20); use=FStar.Tactics.NamedView.fsti(48,4-48,20)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.binder)
     (HasType (FStar.Tactics.NamedView.is_simple_binder @x0) Prims.prop))
    :pattern ((FStar.Tactics.NamedView.is_simple_binder @x0))
    :qid typing_FStar.Tactics.NamedView.is_simple_binder))
  :named typing_FStar.Tactics.NamedView.is_simple_binder))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.simple_binder (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.simple_binder))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.term (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.term))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: simple_binder -> prop
(declare-fun Tm_arrow_e5bc5d9f7b330038b490055bc5739998 () Term)
; kinding_Tm_arrow_e5bc5d9f7b330038b490055bc5739998
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_e5bc5d9f7b330038b490055bc5739998 (Tm_type U_zero))
  :named kinding_Tm_arrow_e5bc5d9f7b330038b490055bc5739998))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(422,52-422,65); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_e5bc5d9f7b330038b490055bc5739998)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_e5bc5d9f7b330038b490055bc5739998))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_e5bc5d9f7b330038b490055bc5739998))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_e5bc5d9f7b330038b490055bc5739998))
; interpretation_Tm_arrow_e5bc5d9f7b330038b490055bc5739998
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(422,52-422,65); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e5bc5d9f7b330038b490055bc5739998)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(422,52-422,65); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 FStar.Tactics.NamedView.simple_binder)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_e5bc5d9f7b330038b490055bc5739998.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_e5bc5d9f7b330038b490055bc5739998))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_e5bc5d9f7b330038b490055bc5739998))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_e5bc5d9f7b330038b490055bc5739998))


; Encoding query formula : forall (s: Prims.string) (t: FStar.Stubs.Reflection.Types.typ).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Tactics.NamedView.simple_binder -> Prims.prop)).
;     (forall (r: FStar.Tactics.NamedView.simple_binder). p r) ==>
;     (forall (k: (_: FStar.Tactics.NamedView.simple_binder -> Prims.prop)).
;         (forall (r: FStar.Tactics.NamedView.simple_binder). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: Prims.nat) (k: (_: FStar.Tactics.NamedView.simple_binder -> Prims.prop)).
;             (forall (r: FStar.Tactics.NamedView.simple_binder). {:pattern Prims.guard_free (k r)}
;                 k r) ==>
;             FStar.Sealed.Inhabited.is_sealed (FStar.Sealed.seal s) /\
;             (forall (return_val: FStar.Stubs.Reflection.V2.Data.ppname_t).
;                 return_val == FStar.Sealed.seal s ==>
;                 (forall (any_result: FStar.Tactics.NamedView.binder).
;                     FStar.Tactics.NamedView.Mkbinder r
;                       (FStar.Sealed.seal s)
;                       t
;                       FStar.Stubs.Reflection.V2.Data.Q_Explicit
;                       [] ==
;                     any_result ==>
;                     FStar.Tactics.NamedView.is_simple_binder (FStar.Tactics.NamedView.Mkbinder r
;                           (FStar.Sealed.seal s)
;                           t
;                           FStar.Stubs.Reflection.V2.Data.Q_Explicit
;                           [])))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fresh_binder_named’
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
      (and (HasType @x0 Prims.string) (HasType @x1 FStar.Stubs.Reflection.Types.typ))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Tm_arrow_e5bc5d9f7b330038b490055bc5739998)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
          (forall ((@x3 Term))
           (! (implies
             (or label_1 (HasType @x3 FStar.Tactics.NamedView.simple_binder))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Tm_arrow_e5bc5d9f7b330038b490055bc5739998)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
             (forall ((@x4 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
                (ApplyTT @x3 @x4))
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(423,10-423,15)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 Prims.nat)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Tm_arrow_e5bc5d9f7b330038b490055bc5739998)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
                   (forall ((@x6 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
                      (ApplyTT @x5 @x6))
                     :pattern ((ApplyTT @x5 @x6))
                     :qid @query.7)))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
                  (and
                   ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(425,13-425,19)
                   (or
                    label_2
                    ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(425,13-425,19)
                    (Valid
                     ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(425,13-425,19)
                     (FStar.Sealed.Inhabited.is_sealed
                      U_zero
                      Prims.string
                      (BoxString (FString_const 0))
                      (FStar.Sealed.seal U_zero Prims.string @x0))))
                   ;; def=Prims.fst(322,2-322,58); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 FStar.Stubs.Reflection.V2.Data.ppname_t)
                       ;; def=Prims.fst(322,26-322,41); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
                       (= @x6 (FStar.Sealed.seal U_zero Prims.string @x0)))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 FStar.Tactics.NamedView.binder)
                          ;; def=FStar.Tactics.V2.Derived.fst(422,52-429,17); use=FStar.Tactics.V2.Derived.fst(422,67-430,3)
                          (=
                           (FStar.Tactics.NamedView.Mkbinder
                            @x4
                            (FStar.Sealed.seal U_zero Prims.string @x0)
                            @x1
                            FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok
                            (Prims.Nil U_zero FStar.Tactics.NamedView.term))
                           @x7))
                         ;; def=FStar.Tactics.NamedView.fsti(49,30-49,48); use=FStar.Tactics.V2.Derived.fst(425,4-429,17)
                         (or
                          label_3
                          ;; def=FStar.Tactics.NamedView.fsti(49,30-49,48); use=FStar.Tactics.V2.Derived.fst(425,4-429,17)
                          (Valid
                           ;; def=FStar.Tactics.NamedView.fsti(49,30-49,48); use=FStar.Tactics.V2.Derived.fst(425,4-429,17)
                           (FStar.Tactics.NamedView.is_simple_binder
                            (FStar.Tactics.NamedView.Mkbinder
                             @x4
                             (FStar.Sealed.seal U_zero Prims.string @x0)
                             @x1
                             FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok
                             (Prims.Nil U_zero FStar.Tactics.NamedView.term))))))
                        :qid @query.9)))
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

; QUERY ID: (FStar.Tactics.V2.Derived.fresh_binder_named, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: simple_binder -> prop
(declare-fun Tm_arrow_e5bc5d9f7b330038b490055bc5739998 () Term)
; kinding_Tm_arrow_e5bc5d9f7b330038b490055bc5739998
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_e5bc5d9f7b330038b490055bc5739998 (Tm_type U_zero))
  :named kinding_Tm_arrow_e5bc5d9f7b330038b490055bc5739998))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(432,33-432,46); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_e5bc5d9f7b330038b490055bc5739998)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_e5bc5d9f7b330038b490055bc5739998))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_e5bc5d9f7b330038b490055bc5739998))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_e5bc5d9f7b330038b490055bc5739998))
; interpretation_Tm_arrow_e5bc5d9f7b330038b490055bc5739998
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(432,33-432,46); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e5bc5d9f7b330038b490055bc5739998)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(432,33-432,46); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 FStar.Tactics.NamedView.simple_binder)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_e5bc5d9f7b330038b490055bc5739998.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_e5bc5d9f7b330038b490055bc5739998))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_e5bc5d9f7b330038b490055bc5739998))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_e5bc5d9f7b330038b490055bc5739998))


; Encoding query formula : forall (t: FStar.Stubs.Reflection.Types.typ).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Tactics.NamedView.simple_binder -> Prims.prop)).
;     (forall (r: FStar.Tactics.NamedView.simple_binder). p r) ==>
;     (forall (k: (_: FStar.Tactics.NamedView.simple_binder -> Prims.prop)).
;         (forall (r: FStar.Tactics.NamedView.simple_binder). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: Prims.nat) (k: (_: FStar.Tactics.NamedView.simple_binder -> Prims.prop)).
;             (forall (r: FStar.Tactics.NamedView.simple_binder). {:pattern Prims.guard_free (k r)}
;                 k r) ==>
;             FStar.Sealed.Inhabited.is_sealed (FStar.Sealed.seal (Prims.strcat "x"
;                       (Prims.string_of_int r))) /\
;             (forall (return_val: FStar.Stubs.Reflection.V2.Data.ppname_t).
;                 return_val == FStar.Sealed.seal (Prims.strcat "x" (Prims.string_of_int r)) ==>
;                 (forall (any_result: FStar.Tactics.NamedView.binder).
;                     FStar.Tactics.NamedView.Mkbinder r
;                       (FStar.Sealed.seal (Prims.strcat "x" (Prims.string_of_int r)))
;                       t
;                       FStar.Stubs.Reflection.V2.Data.Q_Explicit
;                       [] ==
;                     any_result ==>
;                     FStar.Tactics.NamedView.is_simple_binder (FStar.Tactics.NamedView.Mkbinder r
;                           (FStar.Sealed.seal (Prims.strcat "x" (Prims.string_of_int r)))
;                           t
;                           FStar.Stubs.Reflection.V2.Data.Q_Explicit
;                           [])))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fresh_binder’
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
      (HasType @x0 FStar.Stubs.Reflection.Types.typ)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_e5bc5d9f7b330038b490055bc5739998)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 FStar.Tactics.NamedView.simple_binder))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_e5bc5d9f7b330038b490055bc5739998)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(433,10-433,15)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 Prims.nat)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_e5bc5d9f7b330038b490055bc5739998)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7)))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
                  (and
                   ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(435,13-435,41)
                   (or
                    label_2
                    ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(435,13-435,41)
                    (Valid
                     ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(435,13-435,41)
                     (FStar.Sealed.Inhabited.is_sealed
                      U_zero
                      Prims.string
                      (BoxString (FString_const 0))
                      (FStar.Sealed.seal
                       U_zero
                       Prims.string
                       (Prims.strcat (BoxString (FString_const 1)) (Prims.string_of_int @x3))))))
                   ;; def=Prims.fst(322,2-322,58); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 FStar.Stubs.Reflection.V2.Data.ppname_t)
                       ;; def=Prims.fst(322,26-322,41); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
                       (=
                        @x5
                        (FStar.Sealed.seal
                         U_zero
                         Prims.string
                         (Prims.strcat (BoxString (FString_const 1)) (Prims.string_of_int @x3)))))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 FStar.Tactics.NamedView.binder)
                          ;; def=FStar.Tactics.V2.Derived.fst(432,33-439,17); use=FStar.Tactics.V2.Derived.fst(432,48-440,3)
                          (=
                           (FStar.Tactics.NamedView.Mkbinder
                            @x3
                            (FStar.Sealed.seal
                             U_zero
                             Prims.string
                             (Prims.strcat (BoxString (FString_const 1)) (Prims.string_of_int @x3)))
                            @x0
                            FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok
                            (Prims.Nil U_zero FStar.Tactics.NamedView.term))
                           @x6))
                         ;; def=FStar.Tactics.NamedView.fsti(49,30-49,48); use=FStar.Tactics.V2.Derived.fst(435,4-439,17)
                         (or
                          label_3
                          ;; def=FStar.Tactics.NamedView.fsti(49,30-49,48); use=FStar.Tactics.V2.Derived.fst(435,4-439,17)
                          (Valid
                           ;; def=FStar.Tactics.NamedView.fsti(49,30-49,48); use=FStar.Tactics.V2.Derived.fst(435,4-439,17)
                           (FStar.Tactics.NamedView.is_simple_binder
                            (FStar.Tactics.NamedView.Mkbinder
                             @x3
                             (FStar.Sealed.seal
                              U_zero
                              Prims.string
                              (Prims.strcat (BoxString (FString_const 1)) (Prims.string_of_int @x3)))
                             @x0
                             FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok
                             (Prims.Nil U_zero FStar.Tactics.NamedView.term))))))
                        :qid @query.9)))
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

; QUERY ID: (FStar.Tactics.V2.Derived.fresh_binder, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; b: binder -> Prims.prop
(declare-fun Tm_arrow_f6d4516b7e6bd7ec3605b88e45e8cc1c () Term)
; interpretation_Tm_arrow_f6d4516b7e6bd7ec3605b88e45e8cc1c
;;; Fact-ids: Name FStar.Tactics.NamedView.is_simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(48,24-48,30); use=FStar.Tactics.NamedView.fsti(48,24-48,55)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_f6d4516b7e6bd7ec3605b88e45e8cc1c)
     (and
      ;; def=FStar.Tactics.NamedView.fsti(48,24-48,30); use=FStar.Tactics.NamedView.fsti(48,24-48,55)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 FStar.Tactics.NamedView.binder)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.NamedView_interpretation_Tm_arrow_f6d4516b7e6bd7ec3605b88e45e8cc1c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_f6d4516b7e6bd7ec3605b88e45e8cc1c))
    :qid FStar.Tactics.NamedView_interpretation_Tm_arrow_f6d4516b7e6bd7ec3605b88e45e8cc1c))
  :named FStar.Tactics.NamedView_interpretation_Tm_arrow_f6d4516b7e6bd7ec3605b88e45e8cc1c))
; kinding_Tm_arrow_f6d4516b7e6bd7ec3605b88e45e8cc1c
;;; Fact-ids: Name FStar.Tactics.NamedView.is_simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_arrow_f6d4516b7e6bd7ec3605b88e45e8cc1c (Tm_type U_zero))
  :named kinding_Tm_arrow_f6d4516b7e6bd7ec3605b88e45e8cc1c))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (t: FStar.Stubs.Reflection.Types.typ).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Tactics.NamedView.binder -> Prims.prop)).
;     (forall (r: FStar.Tactics.NamedView.binder). p r) ==>
;     (forall (k: (_: FStar.Tactics.NamedView.binder -> Prims.prop)).
;         (forall (r: FStar.Tactics.NamedView.binder). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: Prims.nat) (k: (_: FStar.Tactics.NamedView.binder -> Prims.prop)).
;             (forall (r: FStar.Tactics.NamedView.binder). {:pattern Prims.guard_free (k r)} k r) ==>
;             FStar.Sealed.Inhabited.is_sealed (FStar.Sealed.seal (Prims.strcat "x"
;                       (Prims.string_of_int r)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fresh_implicit_binder’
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
      (HasType @x0 FStar.Stubs.Reflection.Types.typ)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_f6d4516b7e6bd7ec3605b88e45e8cc1c)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(442,50-450,3)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 FStar.Tactics.NamedView.binder))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(442,50-450,3)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(442,50-450,3)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(442,50-450,3)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(442,50-450,3)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_f6d4516b7e6bd7ec3605b88e45e8cc1c)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(442,50-450,3)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(442,50-450,3)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(442,50-450,3)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(443,10-443,15)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 Prims.nat)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_arrow_f6d4516b7e6bd7ec3605b88e45e8cc1c)
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(442,50-450,3)
                   (forall ((@x5 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(442,50-450,3)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(442,50-450,3)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.7)))
                  ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(445,13-445,41)
                  (or
                   label_2
                   ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(445,13-445,41)
                   (Valid
                    ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Tactics.V2.Derived.fst(445,13-445,41)
                    (FStar.Sealed.Inhabited.is_sealed
                     U_zero
                     Prims.string
                     (BoxString (FString_const 0))
                     (FStar.Sealed.seal
                      U_zero
                      Prims.string
                      (Prims.strcat (BoxString (FString_const 1)) (Prims.string_of_int @x3)))))))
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

; QUERY ID: (FStar.Tactics.V2.Derived.fresh_implicit_binder, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Negation (Term) Term)
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
; free var typing
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
(push) ;; push{1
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
 (! ;; def=FStar.Tactics.V2.Derived.fst(452,28-452,32); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(452,28-452,32); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(452,28-452,32); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))


; Encoding query formula : forall (b: Prims.bool).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). b ==> p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} p r ==> k r) ==>
;         (forall (k: (_: Prims.unit -> Prims.prop)).
;             (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r ==> k r) ==>
;             ~(Prims.op_Negation b = true) ==>
;             (forall (b: Prims.bool).
;                 Prims.op_Negation b == b ==> (forall (any_result: Prims.unit). k any_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let guard’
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
      (HasType @x0 Prims.bool)
      ;; def=FStar.Tactics.Effect.fsti(90,19-90,46); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Tactics.V2.Derived.fst(452,11-452,12); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
              (or
               label_2
               ;; def=FStar.Tactics.V2.Derived.fst(452,11-452,12); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
               (BoxBool_proj_0 @x0)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
             (forall ((@x3 Term))
              (! (implies
                ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                (Valid
                 ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                 (ApplyTT @x1 @x3))
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                (Valid
                 ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                 (ApplyTT @x2 @x3)))
               :weight 0
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
                ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                (forall ((@x4 Term))
                 (! (implies
                   ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                   (Valid
                    ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                    (ApplyTT @x2 @x4))
                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                   (Valid
                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                    (ApplyTT @x3 @x4)))
                  :weight 0
                  :pattern ((ApplyTT @x3 @x4))
                  :qid @query.6))
                ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                (not
                 ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                 (= (Prims.op_Negation @x0) (BoxBool true))))
               ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Prims.bool)
                   ;; def=FStar.Tactics.V2.Derived.fst(456,7-458,11); use=FStar.Tactics.V2.Derived.fst(456,7-458,11)
                   (= (Prims.op_Negation @x0) @x4))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 Prims.unit)
                     ;; def=FStar.Tactics.Effect.fsti(134,24-134,27); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(134,24-134,27); use=FStar.Tactics.V2.Derived.fst(456,4-458,11)
                      (ApplyTT @x3 @x5)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.V2.Derived.guard, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun Prims.exn () Term)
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
; Constructor distinct
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (= 329 (Term_constr_id Prims.exn)) :named constructor_distinct_Prims.exn))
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
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (HasType Prims.exn (Tm_type U_zero)) :named function_token_typing_Prims.exn))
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
; free var typing
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (HasType Prims.exn (Tm_type U_zero)) :named typing_Prims.exn))
(push) ;; push{1
; universe local constant
(declare-fun uu___164 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_c56d73c06d4d2a75df1bd3458f0a9b6c (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(460,18-460,32); use=FStar.Tactics.V2.Derived.fst(460,18-460,32)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(460,18-460,32); use=FStar.Tactics.V2.Derived.fst(460,18-460,32)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_c56d73c06d4d2a75df1bd3458f0a9b6c @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_c56d73c06d4d2a75df1bd3458f0a9b6c @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_c56d73c06d4d2a75df1bd3458f0a9b6c.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_c56d73c06d4d2a75df1bd3458f0a9b6c))
  :named non_total_function_typing_Non_total_Tm_arrow_c56d73c06d4d2a75df1bd3458f0a9b6c))
(declare-fun Non_total_Tm_arrow_c456d86687629b1f36dd782ccd811cab (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(460,30-460,42); use=FStar.Tactics.V2.Derived.fst(460,39-460,52)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(460,30-460,42); use=FStar.Tactics.V2.Derived.fst(460,39-460,52)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_c456d86687629b1f36dd782ccd811cab @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_c456d86687629b1f36dd782ccd811cab @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_c456d86687629b1f36dd782ccd811cab.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_c456d86687629b1f36dd782ccd811cab))
  :named non_total_function_typing_Non_total_Tm_arrow_c456d86687629b1f36dd782ccd811cab))



; Encoding query formula : forall ('a: Type)
;   (f: (_: Prims.unit -> FStar.Tactics.Effect.Tac 'a))
;   (h: (_: Prims.exn -> FStar.Tactics.Effect.Tac 'a)).
;   (* - Could not prove post-condition *)
;   forall (p: (_: 'a -> Prims.prop)).
;     (forall (r: 'a). p r) ==>
;     (forall (k: (_: 'a -> Prims.prop)).
;         (forall (r: 'a). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: FStar.Pervasives.either Prims.exn 'a) (k: (_: 'a -> Prims.prop)).
;             (forall (r: 'a). {:pattern Prims.guard_free (k r)} k r) ==>
;             ~(Inl? r) /\ ~(Inr? r) ==> Prims.l_False))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let try_with’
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
       (HasType @x0 (Tm_type uu___164))
       (HasType @x1 (Non_total_Tm_arrow_c56d73c06d4d2a75df1bd3458f0a9b6c @x0))
       (HasType @x2 (Non_total_Tm_arrow_c456d86687629b1f36dd782ccd811cab @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___164))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(461,4-463,16)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 @x0))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(461,4-463,16)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(461,4-463,16)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(461,4-463,16)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(461,4-463,16)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___164))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(461,4-463,16)
             (forall ((@x5 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(461,4-463,16)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(461,4-463,16)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(461,10-461,15)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (FStar.Pervasives.either U_zero uu___164 Prims.exn @x0))
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___164))
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(461,4-463,16)
                   (forall ((@x7 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(461,4-463,16)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(461,4-463,16)
                      (ApplyTT @x6 @x7))
                     :pattern ((ApplyTT @x6 @x7))
                     :qid @query.7))
                   ;; def=FStar.Tactics.V2.Derived.fst(461,10-461,17); use=FStar.Tactics.V2.Derived.fst(461,10-461,17)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(461,10-461,17); use=FStar.Tactics.V2.Derived.fst(461,10-461,17)
                    (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl U_zero uu___164 Prims.exn @x0 @x5)))
                   ;; def=FStar.Tactics.V2.Derived.fst(461,10-461,17); use=FStar.Tactics.V2.Derived.fst(461,10-461,17)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(461,10-461,17); use=FStar.Tactics.V2.Derived.fst(461,10-461,17)
                    (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inr U_zero uu___164 Prims.exn @x0 @x5))))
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

; QUERY ID: (FStar.Tactics.V2.Derived.try_with, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Non_total_Tm_arrow_f0d7bc7829d8ad82e7e2f9a7c72f2a73 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.V2.Derived.op_Less_Bar_Greater; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_f0d7bc7829d8ad82e7e2f9a7c72f2a73 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_f0d7bc7829d8ad82e7e2f9a7c72f2a73 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_f0d7bc7829d8ad82e7e2f9a7c72f2a73.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_f0d7bc7829d8ad82e7e2f9a7c72f2a73))
  :named non_total_function_typing_Non_total_Tm_arrow_f0d7bc7829d8ad82e7e2f9a7c72f2a73))
(push) ;; push{1
; universe local constant
(declare-fun uu___334 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.V2.Derived.repeat (Universe Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.V2.Derived.repeat@tok (Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_b8418e20429e991bebb2a717b53cc81f (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(482,17-482,34); use=FStar.Tactics.V2.Derived.fst(482,30-482,43)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(482,17-482,34); use=FStar.Tactics.V2.Derived.fst(482,30-482,43)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_b8418e20429e991bebb2a717b53cc81f @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_b8418e20429e991bebb2a717b53cc81f @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_b8418e20429e991bebb2a717b53cc81f.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_b8418e20429e991bebb2a717b53cc81f))
  :named non_total_function_typing_Non_total_Tm_arrow_b8418e20429e991bebb2a717b53cc81f))
; _: list a -> prop
(declare-fun Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 (Universe Term) Term)
; kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(482,51-482,59); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(482,51-482,59); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u2 @x3)))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(482,51-482,59); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2))
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(482,51-482,59); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.list @u1 @x2)) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2)))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))


; Encoding query formula : forall (a: Type) (t: (_: Prims.unit -> FStar.Tactics.Effect.Tac a)).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.list a -> Prims.prop)).
;     (forall (r: Prims.list a). p r) ==>
;     (forall (k: (_: Prims.list a -> Prims.prop)).
;         (forall (r: Prims.list a). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: FStar.Pervasives.either Prims.exn a) (k: (_: Prims.list a -> Prims.prop)).
;             (forall (r: Prims.list a). {:pattern Prims.guard_free (k r)} k r) ==>
;             ~(Inl? r) /\ ~(Inr? r) ==> Prims.l_False))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec repeat’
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
       (HasType @x0 (Tm_type uu___334))
       (HasType @x1 (Non_total_Tm_arrow_b8418e20429e991bebb2a717b53cc81f @x0)))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___334 @x0))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
          (forall ((@x3 Term))
           (! (implies
             (or label_1 (HasType @x3 (Prims.list uu___334 @x0)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___334 @x0))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
             (forall ((@x4 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
                (ApplyTT @x3 @x4))
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(483,10-483,15)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (FStar.Pervasives.either U_zero uu___334 Prims.exn @x0))
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 uu___334 @x0))
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
                   (forall ((@x6 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(483,4-485,28)
                      (ApplyTT @x5 @x6))
                     :pattern ((ApplyTT @x5 @x6))
                     :qid @query.7))
                   ;; def=FStar.Tactics.V2.Derived.fst(483,10-483,17); use=FStar.Tactics.V2.Derived.fst(483,10-483,17)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(483,10-483,17); use=FStar.Tactics.V2.Derived.fst(483,10-483,17)
                    (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl U_zero uu___334 Prims.exn @x0 @x4)))
                   ;; def=FStar.Tactics.V2.Derived.fst(483,10-483,17); use=FStar.Tactics.V2.Derived.fst(483,10-483,17)
                   (not
                    ;; def=FStar.Tactics.V2.Derived.fst(483,10-483,17); use=FStar.Tactics.V2.Derived.fst(483,10-483,17)
                    (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inr U_zero uu___334 Prims.exn @x0 @x4))))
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

; QUERY ID: (FStar.Tactics.V2.Derived.repeat, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun FStar.Tactics.NamedView.binding () Term)
(declare-fun Non_total_Tm_arrow_1f2d6c302c8e9edb7a6c0203819cc026 (Term) Term)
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
; Equation for FStar.Tactics.NamedView.binding
;;; Fact-ids: Name FStar.Tactics.NamedView.binding; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.binding FStar.Stubs.Reflection.V2.Data.binding)
  :named equation_FStar.Tactics.NamedView.binding))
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
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.binding; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.binding (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.binding))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binding; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinding; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.binding (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.binding@tok))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.V2.Derived.discard; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_1f2d6c302c8e9edb7a6c0203819cc026 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_1f2d6c302c8e9edb7a6c0203819cc026 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_1f2d6c302c8e9edb7a6c0203819cc026.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_1f2d6c302c8e9edb7a6c0203819cc026))
  :named non_total_function_typing_Non_total_Tm_arrow_1f2d6c302c8e9edb7a6c0203819cc026))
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
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.binding; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.binding (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.binding))
(push) ;; push{1
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.V2.Derived.revert_all (Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.V2.Derived.revert_all@tok () Term)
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
 (! ;; def=FStar.Tactics.V2.Derived.fst(578,43-578,47); use=FStar.Tactics.V2.Derived.fst(579,4-582,26)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(578,43-578,47); use=FStar.Tactics.V2.Derived.fst(579,4-582,26)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(578,43-578,47); use=FStar.Tactics.V2.Derived.fst(579,4-582,26)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))

; Encoding query formula : forall (bs: Prims.list FStar.Tactics.NamedView.binding).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? bs) /\ ~(Cons? bs) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec revert_all’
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
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(579,4-582,26)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(579,4-582,26)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(579,4-582,26)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(579,4-582,26)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(579,4-582,26)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(579,4-582,26)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(579,4-582,26)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(579,4-582,26)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4))
             ;; def=FStar.Tactics.V2.Derived.fst(578,20-578,22); use=FStar.Tactics.V2.Derived.fst(579,10-579,12)
             (not
              ;; def=FStar.Tactics.V2.Derived.fst(578,20-578,22); use=FStar.Tactics.V2.Derived.fst(579,10-579,12)
              (BoxBool_proj_0 (Prims.uu___is_Nil U_zero FStar.Tactics.NamedView.binding @x0)))
             ;; def=FStar.Tactics.V2.Derived.fst(578,20-578,22); use=FStar.Tactics.V2.Derived.fst(579,10-579,12)
             (not
              ;; def=FStar.Tactics.V2.Derived.fst(578,20-578,22); use=FStar.Tactics.V2.Derived.fst(579,10-579,12)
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

; QUERY ID: (FStar.Tactics.V2.Derived.revert_all, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.V2.Derived.__assumption_aux (Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.V2.Derived.__assumption_aux@tok () Term)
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
 (! ;; def=FStar.Tactics.V2.Derived.fst(588,51-588,55); use=FStar.Tactics.V2.Derived.fst(589,4-594,27)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_pre_typing_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(588,51-588,55); use=FStar.Tactics.V2.Derived.fst(589,4-594,27)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Tactics.V2.Derived.fst(588,51-588,55); use=FStar.Tactics.V2.Derived.fst(589,4-594,27)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Tactics.V2.Derived_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))

; Encoding query formula : forall (xs: Prims.list FStar.Tactics.NamedView.binding).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.unit -> Prims.prop)).
;     (forall (r: Prims.unit). p r) ==>
;     (forall (k: (_: Prims.unit -> Prims.prop)).
;         (forall (r: Prims.unit). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec __assumption_aux’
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
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.V2.Derived.fst(589,4-594,27)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.unit))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(589,4-594,27)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(589,4-594,27)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(589,4-594,27)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.V2.Derived.fst(589,4-594,27)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.V2.Derived.fst(589,4-594,27)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(589,4-594,27)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.V2.Derived.fst(589,4-594,27)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4))
             ;; def=FStar.Tactics.V2.Derived.fst(588,26-588,28); use=FStar.Tactics.V2.Derived.fst(589,10-589,12)
             (not
              ;; def=FStar.Tactics.V2.Derived.fst(588,26-588,28); use=FStar.Tactics.V2.Derived.fst(589,10-589,12)
              (BoxBool_proj_0 (Prims.uu___is_Nil U_zero FStar.Tactics.NamedView.binding @x0)))
             ;; def=FStar.Tactics.V2.Derived.fst(588,26-588,28); use=FStar.Tactics.V2.Derived.fst(589,10-589,12)
             (not
              ;; def=FStar.Tactics.V2.Derived.fst(588,26-588,28); use=FStar.Tactics.V2.Derived.fst(589,10-589,12)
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

; QUERY ID: (FStar.Tactics.V2.Derived.__assumption_aux, 1)
; STATUS: unsat
