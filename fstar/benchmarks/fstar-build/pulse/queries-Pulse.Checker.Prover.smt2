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

(push) ;; push{1
(push) ;; push{2
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Stubs.Reflection.Types.name (Dummy_sort) Term)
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
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.string () Term)
; Constructor
(declare-fun Pulse.Checker.Prover.FVarHead (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.FVarHead_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Checker.Prover.MatchHead () Term)
; data constructor proxy: Pulse.Checker.Prover.MatchHead
(declare-fun Pulse.Checker.Prover.MatchHead@tok () Term)
; Constructor
(declare-fun Pulse.Checker.Prover.VarHead (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.VarHead_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Checker.Prover.head_id () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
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
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.FVarHead ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 127)
  (= __@x0 (Pulse.Checker.Prover.FVarHead (Pulse.Checker.Prover.FVarHead_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.MatchHead ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 137) (= __@x0 Pulse.Checker.Prover.MatchHead)))
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.VarHead ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 132)
  (= __@x0 (Pulse.Checker.Prover.VarHead (Pulse.Checker.Prover.VarHead_@_0 __@x0)))))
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
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
  (forall ((@x0 Term))
   (! (= 127 (Term_constr_id (Pulse.Checker.Prover.FVarHead @x0)))
    :pattern ((Pulse.Checker.Prover.FVarHead @x0))
    :qid constructor_distinct_Pulse.Checker.Prover.FVarHead))
  :named constructor_distinct_Pulse.Checker.Prover.FVarHead))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! (= 137 (Term_constr_id Pulse.Checker.Prover.MatchHead))
  :named constructor_distinct_Pulse.Checker.Prover.MatchHead))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
  (forall ((@x0 Term))
   (! (= 132 (Term_constr_id (Pulse.Checker.Prover.VarHead @x0)))
    :pattern ((Pulse.Checker.Prover.VarHead @x0))
    :qid constructor_distinct_Pulse.Checker.Prover.VarHead))
  :named constructor_distinct_Pulse.Checker.Prover.VarHead))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! (= 121 (Term_constr_id Pulse.Checker.Prover.head_id))
  :named constructor_distinct_Pulse.Checker.Prover.head_id))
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
; data constructor typing elim
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.FVarHead @x1) Pulse.Checker.Prover.head_id)
     (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.FVarHead @x1) Pulse.Checker.Prover.head_id))
    :qid data_elim_Pulse.Checker.Prover.FVarHead))
  :named data_elim_Pulse.Checker.Prover.FVarHead))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.VarHead @x1) Pulse.Checker.Prover.head_id)
     (HasTypeFuel @u0 @x1 Prims.nat))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.VarHead @x1) Pulse.Checker.Prover.head_id))
    :qid data_elim_Pulse.Checker.Prover.VarHead))
  :named data_elim_Pulse.Checker.Prover.VarHead))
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
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value))
     (HasTypeFuel @u0 (Pulse.Checker.Prover.FVarHead @x1) Pulse.Checker.Prover.head_id))
    :pattern ((HasTypeFuel @u0 (Pulse.Checker.Prover.FVarHead @x1) Pulse.Checker.Prover.head_id))
    :qid data_typing_intro_Pulse.Checker.Prover.FVarHead@tok))
  :named data_typing_intro_Pulse.Checker.Prover.FVarHead@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(37,4-37,13); use=Pulse.Checker.Prover.fst(37,4-37,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Checker.Prover.MatchHead Pulse.Checker.Prover.head_id)
    :pattern ((HasTypeFuel @u0 Pulse.Checker.Prover.MatchHead Pulse.Checker.Prover.head_id))
    :qid data_typing_intro_Pulse.Checker.Prover.MatchHead@tok))
  :named data_typing_intro_Pulse.Checker.Prover.MatchHead@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.nat)
     (HasTypeFuel @u0 (Pulse.Checker.Prover.VarHead @x1) Pulse.Checker.Prover.head_id))
    :pattern ((HasTypeFuel @u0 (Pulse.Checker.Prover.VarHead @x1) Pulse.Checker.Prover.head_id))
    :qid data_typing_intro_Pulse.Checker.Prover.VarHead@tok))
  :named data_typing_intro_Pulse.Checker.Prover.VarHead@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! (= Pulse.Checker.Prover.MatchHead@tok Pulse.Checker.Prover.MatchHead)
  :named equality_tok_Pulse.Checker.Prover.MatchHead@tok))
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
; inversion axiom
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(34,5-34,12); use=Pulse.Checker.Prover.fst(34,5-34,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.Checker.Prover.head_id)
     (or
      (is-Pulse.Checker.Prover.FVarHead @x1)
      (is-Pulse.Checker.Prover.VarHead @x1)
      (is-Pulse.Checker.Prover.MatchHead @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.Checker.Prover.head_id))
    :qid fuel_guarded_inversion_Pulse.Checker.Prover.head_id))
  :named fuel_guarded_inversion_Pulse.Checker.Prover.head_id))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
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
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Pulse.Checker.Prover.head_id (Tm_type U_zero))
  :named kinding_Pulse.Checker.Prover.head_id@tok))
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
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
  (forall ((@x0 Term))
   (! (= (Pulse.Checker.Prover.FVarHead_@_0 (Pulse.Checker.Prover.FVarHead @x0)) @x0)
    :pattern ((Pulse.Checker.Prover.FVarHead @x0))
    :qid projection_inverse_Pulse.Checker.Prover.FVarHead_@_0))
  :named projection_inverse_Pulse.Checker.Prover.FVarHead_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Checker.Prover.VarHead_@_0 (Pulse.Checker.Prover.VarHead @x0)) @x0)
    :pattern ((Pulse.Checker.Prover.VarHead @x0))
    :qid projection_inverse_Pulse.Checker.Prover.VarHead_@_0))
  :named projection_inverse_Pulse.Checker.Prover.VarHead_@_0))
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
; subterm ordering
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.FVarHead @x1) Pulse.Checker.Prover.head_id)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Checker.Prover.FVarHead @x1))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.FVarHead @x1) Pulse.Checker.Prover.head_id))
    :qid subterm_ordering_Pulse.Checker.Prover.FVarHead))
  :named subterm_ordering_Pulse.Checker.Prover.FVarHead))
; subterm ordering
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.VarHead @x1) Pulse.Checker.Prover.head_id)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Checker.Prover.VarHead @x1))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.VarHead @x1) Pulse.Checker.Prover.head_id))
    :qid subterm_ordering_Pulse.Checker.Prover.VarHead))
  :named subterm_ordering_Pulse.Checker.Prover.VarHead))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.name; Namespace FStar.Stubs.Reflection.Types
(assert
 (! ;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Stubs.Reflection.Types.name @u0) Prims.eqtype)
    :pattern ((FStar.Stubs.Reflection.Types.name @u0))
    :qid typing_FStar.Stubs.Reflection.Types.name))
  :named typing_FStar.Stubs.Reflection.Types.name))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Pulse.Checker.Prover.MatchHead@tok Pulse.Checker.Prover.head_id)
  :named typing_tok_Pulse.Checker.Prover.MatchHead@tok))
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
(push) ;; push{3
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : Prims.hasEq Pulse.Checker.Prover.head_id ==>
; (forall (_0: FStar.Stubs.Reflection.Types.name).
;     (* - Failed to prove that the type\n    ‘Pulse.Checker.Prover.head_id’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;     Prims.hasEq FStar.Stubs.Reflection.Types.name) /\
; (forall (_0: Prims.nat).
;     (* - Failed to prove that the type\n    ‘Pulse.Checker.Prover.head_id’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;     Prims.hasEq Prims.nat)
; Context: While encoding a query
; While typechecking the top-level declaration ‘type Pulse.Checker.Prover.head_id’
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
   (implies
    ;; def=Pulse.Checker.Prover.fst(34,0-37,13); use=Pulse.Checker.Prover.fst(34,0-37,13)
    (Valid
     ;; def=Pulse.Checker.Prover.fst(34,0-37,13); use=Pulse.Checker.Prover.fst(34,0-37,13)
     (Prims.hasEq U_zero Pulse.Checker.Prover.head_id))
    ;; def=Pulse.Checker.Prover.fst(34,0-37,13); use=Pulse.Checker.Prover.fst(34,0-37,13)
    (and
     ;; def=Pulse.Checker.Prover.fst(34,0-37,13); use=Pulse.Checker.Prover.fst(34,0-37,13)
     (forall ((@x0 Term))
      (! (implies
        (HasType @x0 (FStar.Stubs.Reflection.Types.name Dummy_value))
        ;; def=Pulse.Checker.Prover.fst(34,0-37,13); use=Pulse.Checker.Prover.fst(35,16-35,22)
        (or
         label_1
         ;; def=Pulse.Checker.Prover.fst(34,0-37,13); use=Pulse.Checker.Prover.fst(34,0-37,13)
         (Valid
          ;; def=Pulse.Checker.Prover.fst(34,0-37,13); use=Pulse.Checker.Prover.fst(34,0-37,13)
          (Prims.hasEq U_zero (FStar.Stubs.Reflection.Types.name Dummy_value)))))
       :qid @query))
     ;; def=Pulse.Checker.Prover.fst(34,0-37,13); use=Pulse.Checker.Prover.fst(34,0-37,13)
     (forall ((@x0 Term))
      (! (implies
        (HasType @x0 Prims.nat)
        ;; def=Pulse.Checker.Prover.fst(34,0-37,13); use=Pulse.Checker.Prover.fst(36,15-36,18)
        (or
         label_2
         ;; def=Pulse.Checker.Prover.fst(34,0-37,13); use=Pulse.Checker.Prover.fst(34,0-37,13)
         (Valid
          ;; def=Pulse.Checker.Prover.fst(34,0-37,13); use=Pulse.Checker.Prover.fst(34,0-37,13)
          (Prims.hasEq U_zero Prims.nat))))
       :qid @query.1)))))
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

; QUERY ID: (Pulse.Checker.Prover.head_id, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Stubs.Reflection.Types.name (Dummy_sort) Term)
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
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.string () Term)
; Constructor
(declare-fun Pulse.Checker.Prover.FVarHead (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.FVarHead_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Checker.Prover.MatchHead () Term)
; data constructor proxy: Pulse.Checker.Prover.MatchHead
(declare-fun Pulse.Checker.Prover.MatchHead@tok () Term)
; Constructor
(declare-fun Pulse.Checker.Prover.VarHead (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.VarHead_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Checker.Prover.head_id () Term)
(declare-fun Pulse.Checker.Prover.uu___is_FVarHead (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_c82adae571694e6b03c80e06780c161d () Term)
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
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.FVarHead ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 144)
  (= __@x0 (Pulse.Checker.Prover.FVarHead (Pulse.Checker.Prover.FVarHead_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.MatchHead ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 154) (= __@x0 Pulse.Checker.Prover.MatchHead)))
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.VarHead ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 149)
  (= __@x0 (Pulse.Checker.Prover.VarHead (Pulse.Checker.Prover.VarHead_@_0 __@x0)))))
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
; Assumption: Pulse.Checker.Prover.head_id__uu___haseq
;;; Fact-ids: Name Pulse.Checker.Prover.head_id__uu___haseq; Namespace Pulse.Checker.Prover
(assert
 (! (Valid (Prims.hasEq U_zero Pulse.Checker.Prover.head_id))
  :named assumption_Pulse.Checker.Prover.head_id__uu___haseq))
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
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
  (forall ((@x0 Term))
   (! (= 144 (Term_constr_id (Pulse.Checker.Prover.FVarHead @x0)))
    :pattern ((Pulse.Checker.Prover.FVarHead @x0))
    :qid constructor_distinct_Pulse.Checker.Prover.FVarHead))
  :named constructor_distinct_Pulse.Checker.Prover.FVarHead))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! (= 154 (Term_constr_id Pulse.Checker.Prover.MatchHead))
  :named constructor_distinct_Pulse.Checker.Prover.MatchHead))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
  (forall ((@x0 Term))
   (! (= 149 (Term_constr_id (Pulse.Checker.Prover.VarHead @x0)))
    :pattern ((Pulse.Checker.Prover.VarHead @x0))
    :qid constructor_distinct_Pulse.Checker.Prover.VarHead))
  :named constructor_distinct_Pulse.Checker.Prover.VarHead))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! (= 138 (Term_constr_id Pulse.Checker.Prover.head_id))
  :named constructor_distinct_Pulse.Checker.Prover.head_id))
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
; data constructor typing elim
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.FVarHead @x1) Pulse.Checker.Prover.head_id)
     (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.FVarHead @x1) Pulse.Checker.Prover.head_id))
    :qid data_elim_Pulse.Checker.Prover.FVarHead))
  :named data_elim_Pulse.Checker.Prover.FVarHead))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.VarHead @x1) Pulse.Checker.Prover.head_id)
     (HasTypeFuel @u0 @x1 Prims.nat))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.VarHead @x1) Pulse.Checker.Prover.head_id))
    :qid data_elim_Pulse.Checker.Prover.VarHead))
  :named data_elim_Pulse.Checker.Prover.VarHead))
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
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value))
     (HasTypeFuel @u0 (Pulse.Checker.Prover.FVarHead @x1) Pulse.Checker.Prover.head_id))
    :pattern ((HasTypeFuel @u0 (Pulse.Checker.Prover.FVarHead @x1) Pulse.Checker.Prover.head_id))
    :qid data_typing_intro_Pulse.Checker.Prover.FVarHead@tok))
  :named data_typing_intro_Pulse.Checker.Prover.FVarHead@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(37,4-37,13); use=Pulse.Checker.Prover.fst(37,4-37,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Checker.Prover.MatchHead Pulse.Checker.Prover.head_id)
    :pattern ((HasTypeFuel @u0 Pulse.Checker.Prover.MatchHead Pulse.Checker.Prover.head_id))
    :qid data_typing_intro_Pulse.Checker.Prover.MatchHead@tok))
  :named data_typing_intro_Pulse.Checker.Prover.MatchHead@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.nat)
     (HasTypeFuel @u0 (Pulse.Checker.Prover.VarHead @x1) Pulse.Checker.Prover.head_id))
    :pattern ((HasTypeFuel @u0 (Pulse.Checker.Prover.VarHead @x1) Pulse.Checker.Prover.head_id))
    :qid data_typing_intro_Pulse.Checker.Prover.VarHead@tok))
  :named data_typing_intro_Pulse.Checker.Prover.VarHead@tok))
; Discriminator equation
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_FVarHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Checker.Prover.uu___is_FVarHead @x0)
     (BoxBool (is-Pulse.Checker.Prover.FVarHead @x0)))
    :pattern ((Pulse.Checker.Prover.uu___is_FVarHead @x0))
    :qid disc_equation_Pulse.Checker.Prover.FVarHead))
  :named disc_equation_Pulse.Checker.Prover.FVarHead))
; equality for proxy
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! (= Pulse.Checker.Prover.MatchHead@tok Pulse.Checker.Prover.MatchHead)
  :named equality_tok_Pulse.Checker.Prover.MatchHead@tok))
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
; inversion axiom
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(34,5-34,12); use=Pulse.Checker.Prover.fst(34,5-34,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.Checker.Prover.head_id)
     (or
      (is-Pulse.Checker.Prover.FVarHead @x1)
      (is-Pulse.Checker.Prover.VarHead @x1)
      (is-Pulse.Checker.Prover.MatchHead @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.Checker.Prover.head_id))
    :qid fuel_guarded_inversion_Pulse.Checker.Prover.head_id))
  :named fuel_guarded_inversion_Pulse.Checker.Prover.head_id))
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
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_c82adae571694e6b03c80e06780c161d
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__FVarHead__item___0; Namespace Pulse.Checker.Prover
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_c82adae571694e6b03c80e06780c161d))
   (Valid (Prims.hasEq U_zero Pulse.Checker.Prover.head_id)))
  :named haseqTm_refine_c82adae571694e6b03c80e06780c161d))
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
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Pulse.Checker.Prover.head_id (Tm_type U_zero))
  :named kinding_Pulse.Checker.Prover.head_id@tok))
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
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
  (forall ((@x0 Term))
   (! (= (Pulse.Checker.Prover.FVarHead_@_0 (Pulse.Checker.Prover.FVarHead @x0)) @x0)
    :pattern ((Pulse.Checker.Prover.FVarHead @x0))
    :qid projection_inverse_Pulse.Checker.Prover.FVarHead_@_0))
  :named projection_inverse_Pulse.Checker.Prover.FVarHead_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Checker.Prover.VarHead_@_0 (Pulse.Checker.Prover.VarHead @x0)) @x0)
    :pattern ((Pulse.Checker.Prover.VarHead @x0))
    :qid projection_inverse_Pulse.Checker.Prover.VarHead_@_0))
  :named projection_inverse_Pulse.Checker.Prover.VarHead_@_0))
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
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__FVarHead__item___0; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_c82adae571694e6b03c80e06780c161d)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Checker.Prover.head_id)
      ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
      (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_FVarHead @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_c82adae571694e6b03c80e06780c161d))
    :qid refinement_interpretation_Tm_refine_c82adae571694e6b03c80e06780c161d))
  :named refinement_interpretation_Tm_refine_c82adae571694e6b03c80e06780c161d))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__FVarHead__item___0; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Tm_refine_c82adae571694e6b03c80e06780c161d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_c82adae571694e6b03c80e06780c161d))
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
; subterm ordering
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.FVarHead @x1) Pulse.Checker.Prover.head_id)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Checker.Prover.FVarHead @x1))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.FVarHead @x1) Pulse.Checker.Prover.head_id))
    :qid subterm_ordering_Pulse.Checker.Prover.FVarHead))
  :named subterm_ordering_Pulse.Checker.Prover.FVarHead))
; subterm ordering
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.VarHead @x1) Pulse.Checker.Prover.head_id)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Checker.Prover.VarHead @x1))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.VarHead @x1) Pulse.Checker.Prover.head_id))
    :qid subterm_ordering_Pulse.Checker.Prover.VarHead))
  :named subterm_ordering_Pulse.Checker.Prover.VarHead))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.name; Namespace FStar.Stubs.Reflection.Types
(assert
 (! ;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Stubs.Reflection.Types.name @u0) Prims.eqtype)
    :pattern ((FStar.Stubs.Reflection.Types.name @u0))
    :qid typing_FStar.Stubs.Reflection.Types.name))
  :named typing_FStar.Stubs.Reflection.Types.name))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_FVarHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Checker.Prover.head_id)
     (HasType (Pulse.Checker.Prover.uu___is_FVarHead @x0) Prims.bool))
    :pattern ((Pulse.Checker.Prover.uu___is_FVarHead @x0))
    :qid typing_Pulse.Checker.Prover.uu___is_FVarHead))
  :named typing_Pulse.Checker.Prover.uu___is_FVarHead))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Checker.Prover.head_id; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.FVarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.VarHead; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Pulse.Checker.Prover.MatchHead@tok Pulse.Checker.Prover.head_id)
  :named typing_tok_Pulse.Checker.Prover.MatchHead@tok))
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
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.head_id{FVarHead? _}).
;   (* - Could not prove post-condition *) ~(FVarHead? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__FVarHead__item___0’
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
       (HasType @x0 Tm_refine_c82adae571694e6b03c80e06780c161d)
       ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
       (not
        ;; def=Pulse.Checker.Prover.fst(35,4-35,12); use=Pulse.Checker.Prover.fst(35,4-35,12)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_FVarHead @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__FVarHead__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Checker.Prover.uu___is_VarHead (Term) Term)
(declare-fun Tm_refine_30569ceef02a7f200a925bf684aa9b34 () Term)
; Discriminator equation
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_VarHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Checker.Prover.uu___is_VarHead @x0) (BoxBool (is-Pulse.Checker.Prover.VarHead @x0)))
    :pattern ((Pulse.Checker.Prover.uu___is_VarHead @x0))
    :qid disc_equation_Pulse.Checker.Prover.VarHead))
  :named disc_equation_Pulse.Checker.Prover.VarHead))
; haseq for Tm_refine_30569ceef02a7f200a925bf684aa9b34
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__VarHead__item___0; Namespace Pulse.Checker.Prover
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_30569ceef02a7f200a925bf684aa9b34))
   (Valid (Prims.hasEq U_zero Pulse.Checker.Prover.head_id)))
  :named haseqTm_refine_30569ceef02a7f200a925bf684aa9b34))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__VarHead__item___0; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_30569ceef02a7f200a925bf684aa9b34)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Checker.Prover.head_id)
      ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
      (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_VarHead @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_30569ceef02a7f200a925bf684aa9b34))
    :qid refinement_interpretation_Tm_refine_30569ceef02a7f200a925bf684aa9b34))
  :named refinement_interpretation_Tm_refine_30569ceef02a7f200a925bf684aa9b34))
; refinement kinding
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__VarHead__item___0; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Tm_refine_30569ceef02a7f200a925bf684aa9b34 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_30569ceef02a7f200a925bf684aa9b34))
; free var typing
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_VarHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Checker.Prover.head_id)
     (HasType (Pulse.Checker.Prover.uu___is_VarHead @x0) Prims.bool))
    :pattern ((Pulse.Checker.Prover.uu___is_VarHead @x0))
    :qid typing_Pulse.Checker.Prover.uu___is_VarHead))
  :named typing_Pulse.Checker.Prover.uu___is_VarHead))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.head_id{VarHead? _}).
;   (* - Could not prove post-condition *) ~(VarHead? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__VarHead__item___0’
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
       (HasType @x0 Tm_refine_30569ceef02a7f200a925bf684aa9b34)
       ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
       (not
        ;; def=Pulse.Checker.Prover.fst(36,4-36,11); use=Pulse.Checker.Prover.fst(36,4-36,11)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_VarHead @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__VarHead__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Pulse.Checker.Prover.uu___is_MatchHead (Term) Term)
; Discriminator equation
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(37,4-37,13); use=Pulse.Checker.Prover.fst(37,4-37,13)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Checker.Prover.uu___is_MatchHead @x0)
     (BoxBool (is-Pulse.Checker.Prover.MatchHead @x0)))
    :pattern ((Pulse.Checker.Prover.uu___is_MatchHead @x0))
    :qid disc_equation_Pulse.Checker.Prover.MatchHead))
  :named disc_equation_Pulse.Checker.Prover.MatchHead))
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
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_MatchHead; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(37,4-37,13); use=Pulse.Checker.Prover.fst(37,4-37,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Checker.Prover.head_id)
     (HasType (Pulse.Checker.Prover.uu___is_MatchHead @x0) Prims.bool))
    :pattern ((Pulse.Checker.Prover.uu___is_MatchHead @x0))
    :qid typing_Pulse.Checker.Prover.uu___is_MatchHead))
  :named typing_Pulse.Checker.Prover.uu___is_MatchHead))
(push) ;; push{1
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
 (! ;; def=Pulse.Show.fsti(25,18-25,24); use=Pulse.Checker.Prover.fst(40,9-43,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
    :qid Pulse.Checker.Prover_pre_typing_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
  :named Pulse.Checker.Prover_pre_typing_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
; interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Show.fsti(25,18-25,24); use=Pulse.Checker.Prover.fst(40,9-43,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
     (and
      ;; def=Pulse.Show.fsti(25,18-25,24); use=Pulse.Checker.Prover.fst(40,9-43,29)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.string) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Checker.Prover_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
    :qid Pulse.Checker.Prover_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
  :named Pulse.Checker.Prover_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))

; Encoding query formula : forall (_: Pulse.Checker.Prover.head_id).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.string -> Prims.prop)).
;     (forall (r: Prims.string). p r) ==>
;     (forall (k: (_: Prims.string -> Prims.prop)).
;         (forall (r: Prims.string). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(FVarHead? _) /\ ~(VarHead? _) /\ ~(MatchHead? _) ==> Prims.l_False)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let show_head_id’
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
      (HasType @x0 Pulse.Checker.Prover.head_id)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Checker.Prover.fst(40,9-43,29)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.string))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Checker.Prover.fst(40,9-43,29)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Checker.Prover.fst(40,9-43,29)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Checker.Prover.fst(40,9-43,29)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Checker.Prover.fst(40,9-43,29)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.Prover.fst(40,9-43,29)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.Prover.fst(40,9-43,29)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.Prover.fst(40,9-43,29)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4))
             ;; def=Pulse.Checker.Prover.fst(40,10-43,28); use=Pulse.Checker.Prover.fst(40,10-43,28)
             (not
              ;; def=Pulse.Checker.Prover.fst(40,10-43,28); use=Pulse.Checker.Prover.fst(40,10-43,28)
              (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_FVarHead @x0)))
             ;; def=Pulse.Checker.Prover.fst(40,10-43,28); use=Pulse.Checker.Prover.fst(40,10-43,28)
             (not
              ;; def=Pulse.Checker.Prover.fst(40,10-43,28); use=Pulse.Checker.Prover.fst(40,10-43,28)
              (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_VarHead @x0)))
             ;; def=Pulse.Checker.Prover.fst(40,10-43,28); use=Pulse.Checker.Prover.fst(40,10-43,28)
             (not
              ;; def=Pulse.Checker.Prover.fst(40,10-43,28); use=Pulse.Checker.Prover.fst(40,10-43,28)
              (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_MatchHead @x0))))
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

; QUERY ID: (Pulse.Checker.Prover.show_head_id, 1)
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
(declare-fun FStar.Reflection.Typing.pp_name_t () Term)
(declare-fun FStar.Sealed.Inhabited.is_sealed (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.seal (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed (Universe Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed_ (Universe Term Term) Term)
(declare-fun FStar.Sealed.seal (Universe Term Term) Term)
(declare-fun FStar.Sealed.sealed (Universe Term) Term)
(declare-fun FStar.Stubs.Reflection.Types.term () Term)
(declare-fun FStar.Stubs.Reflection.Types.universe () Term)
(declare-fun Prims.l_True () Term)
; Constructor
(declare-fun Pulse.Checker.Prover.Atom (Term Term Term Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.Atom_@duplicable (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.Atom_@head (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.Atom_@mkeys (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.Atom_@t (Term) Term)
; Constructor
(declare-fun Pulse.Checker.Prover.Exists (Term Term Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.Exists_@b (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.Exists_@body (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.Exists_@u (Term) Term)
; Constructor
(declare-fun Pulse.Checker.Prover.IsUnreachable () Term)
; data constructor proxy: Pulse.Checker.Prover.IsUnreachable
(declare-fun Pulse.Checker.Prover.IsUnreachable@tok () Term)
; Constructor
(declare-fun Pulse.Checker.Prover.Pure (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.Pure_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Checker.Prover.Unknown (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.Unknown_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Checker.Prover.WithPure (Term Term Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.WithPure_@_0 (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.WithPure_@_1 (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.WithPure_@body (Term) Term)
; Constructor
(declare-fun Pulse.Checker.Prover.slprop_view () Term)
(declare-fun Pulse.Checker.Prover.uu___is_Pure (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.Mkbinder (Term Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkbinder_@binder_attrs (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkbinder_@binder_ppname (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkbinder_@binder_ty (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.Mkppname0 (Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkppname0_@name (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkppname0_@range (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.binder () Term)
(declare-fun Pulse.Syntax.Base.ppname () Term)
; Constructor
(declare-fun Pulse.Syntax.Base.ppname0 () Term)
(declare-fun Pulse.Syntax.Base.range () Term)
(declare-fun Pulse.Syntax.Base.slprop () Term)
(declare-fun Pulse.Syntax.Base.term () Term)
(declare-fun Pulse.Syntax.Base.universe () Term)
(declare-fun Tm_refine_259301b7fcc843f98be39354d43c326a () Term)
(declare-fun Tm_refine_7e75d739e79b03c778243bc861740e44 (Universe Term Term) Term)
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
(define-fun is-Pulse.Checker.Prover.Atom ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 199)
  (=
   __@x0
   (Pulse.Checker.Prover.Atom
    (Pulse.Checker.Prover.Atom_@head __@x0)
    (Pulse.Checker.Prover.Atom_@duplicable __@x0)
    (Pulse.Checker.Prover.Atom_@mkeys __@x0)
    (Pulse.Checker.Prover.Atom_@t __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.Exists ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 194)
  (=
   __@x0
   (Pulse.Checker.Prover.Exists
    (Pulse.Checker.Prover.Exists_@u __@x0)
    (Pulse.Checker.Prover.Exists_@b __@x0)
    (Pulse.Checker.Prover.Exists_@body __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.IsUnreachable ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 192) (= __@x0 Pulse.Checker.Prover.IsUnreachable)))
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.Pure ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 182)
  (= __@x0 (Pulse.Checker.Prover.Pure (Pulse.Checker.Prover.Pure_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.Unknown ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 204)
  (= __@x0 (Pulse.Checker.Prover.Unknown (Pulse.Checker.Prover.Unknown_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.WithPure ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 187)
  (=
   __@x0
   (Pulse.Checker.Prover.WithPure
    (Pulse.Checker.Prover.WithPure_@_0 __@x0)
    (Pulse.Checker.Prover.WithPure_@_1 __@x0)
    (Pulse.Checker.Prover.WithPure_@body __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Base.Mkbinder ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 193)
  (=
   __@x0
   (Pulse.Syntax.Base.Mkbinder
    (Pulse.Syntax.Base.Mkbinder_@binder_ty __@x0)
    (Pulse.Syntax.Base.Mkbinder_@binder_ppname __@x0)
    (Pulse.Syntax.Base.Mkbinder_@binder_attrs __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Base.Mkppname0 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 107)
  (=
   __@x0
   (Pulse.Syntax.Base.Mkppname0
    (Pulse.Syntax.Base.Mkppname0_@name __@x0)
    (Pulse.Syntax.Base.Mkppname0_@range __@x0)))))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 137 (Term_constr_id FStar.Stubs.Reflection.Types.universe))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.universe))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,4-50,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 199 (Term_constr_id (Pulse.Checker.Prover.Atom @x0 @x1 @x2 @x3)))
    :pattern ((Pulse.Checker.Prover.Atom @x0 @x1 @x2 @x3))
    :qid constructor_distinct_Pulse.Checker.Prover.Atom))
  :named constructor_distinct_Pulse.Checker.Prover.Atom))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,4-49,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 194 (Term_constr_id (Pulse.Checker.Prover.Exists @x0 @x1 @x2)))
    :pattern ((Pulse.Checker.Prover.Exists @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Checker.Prover.Exists))
  :named constructor_distinct_Pulse.Checker.Prover.Exists))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! (= 192 (Term_constr_id Pulse.Checker.Prover.IsUnreachable))
  :named constructor_distinct_Pulse.Checker.Prover.IsUnreachable))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(46,4-46,8); use=Pulse.Checker.Prover.fst(46,4-46,8)
  (forall ((@x0 Term))
   (! (= 182 (Term_constr_id (Pulse.Checker.Prover.Pure @x0)))
    :pattern ((Pulse.Checker.Prover.Pure @x0))
    :qid constructor_distinct_Pulse.Checker.Prover.Pure))
  :named constructor_distinct_Pulse.Checker.Prover.Pure))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(51,4-51,11); use=Pulse.Checker.Prover.fst(51,4-51,11)
  (forall ((@x0 Term))
   (! (= 204 (Term_constr_id (Pulse.Checker.Prover.Unknown @x0)))
    :pattern ((Pulse.Checker.Prover.Unknown @x0))
    :qid constructor_distinct_Pulse.Checker.Prover.Unknown))
  :named constructor_distinct_Pulse.Checker.Prover.Unknown))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 187 (Term_constr_id (Pulse.Checker.Prover.WithPure @x0 @x1 @x2)))
    :pattern ((Pulse.Checker.Prover.WithPure @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Checker.Prover.WithPure))
  :named constructor_distinct_Pulse.Checker.Prover.WithPure))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! (= 176 (Term_constr_id Pulse.Checker.Prover.slprop_view))
  :named constructor_distinct_Pulse.Checker.Prover.slprop_view))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 193 (Term_constr_id (Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2)))
    :pattern ((Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Syntax.Base.Mkbinder))
  :named constructor_distinct_Pulse.Syntax.Base.Mkbinder))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 107 (Term_constr_id (Pulse.Syntax.Base.Mkppname0 @x0 @x1)))
    :pattern ((Pulse.Syntax.Base.Mkppname0 @x0 @x1))
    :qid constructor_distinct_Pulse.Syntax.Base.Mkppname0))
  :named constructor_distinct_Pulse.Syntax.Base.Mkppname0))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! (= 187 (Term_constr_id Pulse.Syntax.Base.binder))
  :named constructor_distinct_Pulse.Syntax.Base.binder))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! (= 101 (Term_constr_id Pulse.Syntax.Base.ppname0))
  :named constructor_distinct_Pulse.Syntax.Base.ppname0))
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
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,4-50,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Checker.Prover.Atom @x1 @x2 @x3 @x4)
      Pulse.Checker.Prover.slprop_view)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Checker.Prover.head_id)
      (HasTypeFuel @u0 @x2 Prims.bool)
      (HasTypeFuel
       @u0
       @x3
       (FStar.Pervasives.Native.option U_zero (Prims.list U_zero Pulse.Syntax.Base.term)))
      (HasTypeFuel @u0 @x4 Pulse.Syntax.Base.slprop)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Checker.Prover.Atom @x1 @x2 @x3 @x4)
       Pulse.Checker.Prover.slprop_view))
    :qid data_elim_Pulse.Checker.Prover.Atom))
  :named data_elim_Pulse.Checker.Prover.Atom))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,4-49,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Checker.Prover.Exists @x1 @x2 @x3)
      Pulse.Checker.Prover.slprop_view)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.universe)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.binder)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Checker.Prover.Exists @x1 @x2 @x3)
       Pulse.Checker.Prover.slprop_view))
    :qid data_elim_Pulse.Checker.Prover.Exists))
  :named data_elim_Pulse.Checker.Prover.Exists))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(46,4-46,8); use=Pulse.Checker.Prover.fst(46,4-46,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.Pure @x1) Pulse.Checker.Prover.slprop_view)
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.Pure @x1) Pulse.Checker.Prover.slprop_view))
    :qid data_elim_Pulse.Checker.Prover.Pure))
  :named data_elim_Pulse.Checker.Prover.Pure))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(51,4-51,11); use=Pulse.Checker.Prover.fst(51,4-51,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.Unknown @x1) Pulse.Checker.Prover.slprop_view)
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.slprop))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.Unknown @x1) Pulse.Checker.Prover.slprop_view))
    :qid data_elim_Pulse.Checker.Prover.Unknown))
  :named data_elim_Pulse.Checker.Prover.Unknown))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Checker.Prover.WithPure @x1 @x2 @x3)
      Pulse.Checker.Prover.slprop_view)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.ppname)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Checker.Prover.WithPure @x1 @x2 @x3)
       Pulse.Checker.Prover.slprop_view))
    :qid data_elim_Pulse.Checker.Prover.WithPure))
  :named data_elim_Pulse.Checker.Prover.WithPure))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3) Pulse.Syntax.Base.binder)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.ppname)
      (HasTypeFuel @u0 @x3 (Prims.list U_zero Pulse.Syntax.Base.term))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3) Pulse.Syntax.Base.binder))
    :qid data_elim_Pulse.Syntax.Base.Mkbinder))
  :named data_elim_Pulse.Syntax.Base.Mkbinder))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkppname0 @x1 @x2) Pulse.Syntax.Base.ppname0)
     (and
      (HasTypeFuel @u0 @x1 FStar.Reflection.Typing.pp_name_t)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.range)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkppname0 @x1 @x2) Pulse.Syntax.Base.ppname0))
    :qid data_elim_Pulse.Syntax.Base.Mkppname0))
  :named data_elim_Pulse.Syntax.Base.Mkppname0))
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
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,4-50,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Checker.Prover.head_id)
      (HasTypeFuel @u0 @x2 Prims.bool)
      (HasTypeFuel
       @u0
       @x3
       (FStar.Pervasives.Native.option U_zero (Prims.list U_zero Pulse.Syntax.Base.term)))
      (HasTypeFuel @u0 @x4 Pulse.Syntax.Base.slprop))
     (HasTypeFuel @u0 (Pulse.Checker.Prover.Atom @x1 @x2 @x3 @x4) Pulse.Checker.Prover.slprop_view))
    :pattern
     ((HasTypeFuel @u0 (Pulse.Checker.Prover.Atom @x1 @x2 @x3 @x4) Pulse.Checker.Prover.slprop_view))
    :qid data_typing_intro_Pulse.Checker.Prover.Atom@tok))
  :named data_typing_intro_Pulse.Checker.Prover.Atom@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,4-49,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.universe)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.binder)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.term))
     (HasTypeFuel @u0 (Pulse.Checker.Prover.Exists @x1 @x2 @x3) Pulse.Checker.Prover.slprop_view))
    :pattern
     ((HasTypeFuel @u0 (Pulse.Checker.Prover.Exists @x1 @x2 @x3) Pulse.Checker.Prover.slprop_view))
    :qid data_typing_intro_Pulse.Checker.Prover.Exists@tok))
  :named data_typing_intro_Pulse.Checker.Prover.Exists@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(48,4-48,17); use=Pulse.Checker.Prover.fst(48,4-48,17)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Checker.Prover.IsUnreachable Pulse.Checker.Prover.slprop_view)
    :pattern ((HasTypeFuel @u0 Pulse.Checker.Prover.IsUnreachable Pulse.Checker.Prover.slprop_view))
    :qid data_typing_intro_Pulse.Checker.Prover.IsUnreachable@tok))
  :named data_typing_intro_Pulse.Checker.Prover.IsUnreachable@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(46,4-46,8); use=Pulse.Checker.Prover.fst(46,4-46,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
     (HasTypeFuel @u0 (Pulse.Checker.Prover.Pure @x1) Pulse.Checker.Prover.slprop_view))
    :pattern ((HasTypeFuel @u0 (Pulse.Checker.Prover.Pure @x1) Pulse.Checker.Prover.slprop_view))
    :qid data_typing_intro_Pulse.Checker.Prover.Pure@tok))
  :named data_typing_intro_Pulse.Checker.Prover.Pure@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(51,4-51,11); use=Pulse.Checker.Prover.fst(51,4-51,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.slprop)
     (HasTypeFuel @u0 (Pulse.Checker.Prover.Unknown @x1) Pulse.Checker.Prover.slprop_view))
    :pattern ((HasTypeFuel @u0 (Pulse.Checker.Prover.Unknown @x1) Pulse.Checker.Prover.slprop_view))
    :qid data_typing_intro_Pulse.Checker.Prover.Unknown@tok))
  :named data_typing_intro_Pulse.Checker.Prover.Unknown@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.ppname)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.term))
     (HasTypeFuel @u0 (Pulse.Checker.Prover.WithPure @x1 @x2 @x3) Pulse.Checker.Prover.slprop_view))
    :pattern
     ((HasTypeFuel @u0 (Pulse.Checker.Prover.WithPure @x1 @x2 @x3) Pulse.Checker.Prover.slprop_view))
    :qid data_typing_intro_Pulse.Checker.Prover.WithPure@tok))
  :named data_typing_intro_Pulse.Checker.Prover.WithPure@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.ppname)
      (HasTypeFuel @u0 @x3 (Prims.list U_zero Pulse.Syntax.Base.term)))
     (HasTypeFuel @u0 (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3) Pulse.Syntax.Base.binder))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3) Pulse.Syntax.Base.binder))
    :qid data_typing_intro_Pulse.Syntax.Base.Mkbinder@tok))
  :named data_typing_intro_Pulse.Syntax.Base.Mkbinder@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Reflection.Typing.pp_name_t)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.range))
     (HasTypeFuel @u0 (Pulse.Syntax.Base.Mkppname0 @x1 @x2) Pulse.Syntax.Base.ppname0))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Base.Mkppname0 @x1 @x2) Pulse.Syntax.Base.ppname0))
    :qid data_typing_intro_Pulse.Syntax.Base.Mkppname0@tok))
  :named data_typing_intro_Pulse.Syntax.Base.Mkppname0@tok))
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
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_Pure; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(46,4-46,8); use=Pulse.Checker.Prover.fst(46,4-46,8)
  (forall ((@x0 Term))
   (! (= (Pulse.Checker.Prover.uu___is_Pure @x0) (BoxBool (is-Pulse.Checker.Prover.Pure @x0)))
    :pattern ((Pulse.Checker.Prover.uu___is_Pure @x0))
    :qid disc_equation_Pulse.Checker.Prover.Pure))
  :named disc_equation_Pulse.Checker.Prover.Pure))
; equality for proxy
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! (= Pulse.Checker.Prover.IsUnreachable@tok Pulse.Checker.Prover.IsUnreachable)
  :named equality_tok_Pulse.Checker.Prover.IsUnreachable@tok))
; Equation for FStar.Reflection.Typing.pp_name_t
;;; Fact-ids: Name FStar.Reflection.Typing.pp_name_t; Namespace FStar.Reflection.Typing
(assert
 (! (=
   FStar.Reflection.Typing.pp_name_t
   (FStar.Sealed.Inhabited.sealed U_zero Prims.string (BoxString (FString_const 0))))
  :named equation_FStar.Reflection.Typing.pp_name_t))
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
; Equation for Pulse.Syntax.Base.ppname
;;; Fact-ids: Name Pulse.Syntax.Base.ppname; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.ppname Pulse.Syntax.Base.ppname0) :named equation_Pulse.Syntax.Base.ppname))
; Equation for Pulse.Syntax.Base.range
;;; Fact-ids: Name Pulse.Syntax.Base.range; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.range (FStar.Sealed.sealed U_zero (FStar.Range.range Dummy_value)))
  :named equation_Pulse.Syntax.Base.range))
; Equation for Pulse.Syntax.Base.slprop
;;; Fact-ids: Name Pulse.Syntax.Base.slprop; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.slprop Pulse.Syntax.Base.term) :named equation_Pulse.Syntax.Base.slprop))
; Equation for Pulse.Syntax.Base.term
;;; Fact-ids: Name Pulse.Syntax.Base.term; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.term FStar.Stubs.Reflection.Types.term)
  :named equation_Pulse.Syntax.Base.term))
; Equation for Pulse.Syntax.Base.universe
;;; Fact-ids: Name Pulse.Syntax.Base.universe; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.universe FStar.Stubs.Reflection.Types.universe)
  :named equation_Pulse.Syntax.Base.universe))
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
; inversion axiom
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(45,10-45,21); use=Pulse.Checker.Prover.fst(45,10-45,21)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.Checker.Prover.slprop_view)
     (or
      (is-Pulse.Checker.Prover.Pure @x1)
      (is-Pulse.Checker.Prover.WithPure @x1)
      (is-Pulse.Checker.Prover.IsUnreachable @x1)
      (is-Pulse.Checker.Prover.Exists @x1)
      (is-Pulse.Checker.Prover.Atom @x1)
      (is-Pulse.Checker.Prover.Unknown @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.Checker.Prover.slprop_view))
    :qid fuel_guarded_inversion_Pulse.Checker.Prover.slprop_view))
  :named fuel_guarded_inversion_Pulse.Checker.Prover.slprop_view))
; inversion axiom
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.binder) (is-Pulse.Syntax.Base.Mkbinder @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Syntax.Base.binder))
    :qid fuel_guarded_inversion_Pulse.Syntax.Base.binder))
  :named fuel_guarded_inversion_Pulse.Syntax.Base.binder))
; inversion axiom
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.ppname0) (is-Pulse.Syntax.Base.Mkppname0 @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Syntax.Base.ppname0))
    :qid fuel_guarded_inversion_Pulse.Syntax.Base.ppname0))
  :named fuel_guarded_inversion_Pulse.Syntax.Base.ppname0))
; function token typing
;;; Fact-ids: Name FStar.Reflection.Typing.pp_name_t; Namespace FStar.Reflection.Typing
(assert
 (! (HasType FStar.Reflection.Typing.pp_name_t (Tm_type U_zero))
  :named function_token_typing_FStar.Reflection.Typing.pp_name_t))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Pulse.Syntax.Base.ppname; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.ppname (Tm_type U_zero))
  :named function_token_typing_Pulse.Syntax.Base.ppname))
; function token typing
;;; Fact-ids: Name Pulse.Syntax.Base.range; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.range (Tm_type U_zero))
  :named function_token_typing_Pulse.Syntax.Base.range))
; function token typing
;;; Fact-ids: Name Pulse.Syntax.Base.slprop; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.slprop (Tm_type U_zero))
  :named function_token_typing_Pulse.Syntax.Base.slprop))
; function token typing
;;; Fact-ids: Name Pulse.Syntax.Base.term; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.term (Tm_type U_zero))
  :named function_token_typing_Pulse.Syntax.Base.term))
; function token typing
;;; Fact-ids: Name Pulse.Syntax.Base.universe; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.universe (Tm_type U_zero))
  :named function_token_typing_Pulse.Syntax.Base.universe))
; haseq for Tm_refine_259301b7fcc843f98be39354d43c326a
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__Pure__item___0; Namespace Pulse.Checker.Prover
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_259301b7fcc843f98be39354d43c326a))
   (Valid (Prims.hasEq U_zero Pulse.Checker.Prover.slprop_view)))
  :named haseqTm_refine_259301b7fcc843f98be39354d43c326a))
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
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Pulse.Checker.Prover.slprop_view (Tm_type U_zero))
  :named kinding_Pulse.Checker.Prover.slprop_view@tok))
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.binder (Tm_type U_zero)) :named kinding_Pulse.Syntax.Base.binder@tok))
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.ppname0 (Tm_type U_zero))
  :named kinding_Pulse.Syntax.Base.ppname0@tok))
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
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,4-50,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Checker.Prover.Atom_@duplicable (Pulse.Checker.Prover.Atom @x0 @x1 @x2 @x3)) @x1)
    :pattern ((Pulse.Checker.Prover.Atom @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Checker.Prover.Atom_@duplicable))
  :named projection_inverse_Pulse.Checker.Prover.Atom_@duplicable))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,4-50,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Checker.Prover.Atom_@head (Pulse.Checker.Prover.Atom @x0 @x1 @x2 @x3)) @x0)
    :pattern ((Pulse.Checker.Prover.Atom @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Checker.Prover.Atom_@head))
  :named projection_inverse_Pulse.Checker.Prover.Atom_@head))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,4-50,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Checker.Prover.Atom_@mkeys (Pulse.Checker.Prover.Atom @x0 @x1 @x2 @x3)) @x2)
    :pattern ((Pulse.Checker.Prover.Atom @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Checker.Prover.Atom_@mkeys))
  :named projection_inverse_Pulse.Checker.Prover.Atom_@mkeys))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,4-50,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Checker.Prover.Atom_@t (Pulse.Checker.Prover.Atom @x0 @x1 @x2 @x3)) @x3)
    :pattern ((Pulse.Checker.Prover.Atom @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Checker.Prover.Atom_@t))
  :named projection_inverse_Pulse.Checker.Prover.Atom_@t))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,4-49,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Checker.Prover.Exists_@b (Pulse.Checker.Prover.Exists @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.Checker.Prover.Exists @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Checker.Prover.Exists_@b))
  :named projection_inverse_Pulse.Checker.Prover.Exists_@b))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,4-49,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Checker.Prover.Exists_@body (Pulse.Checker.Prover.Exists @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.Checker.Prover.Exists @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Checker.Prover.Exists_@body))
  :named projection_inverse_Pulse.Checker.Prover.Exists_@body))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,4-49,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Checker.Prover.Exists_@u (Pulse.Checker.Prover.Exists @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Checker.Prover.Exists @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Checker.Prover.Exists_@u))
  :named projection_inverse_Pulse.Checker.Prover.Exists_@u))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(46,4-46,8); use=Pulse.Checker.Prover.fst(46,4-46,8)
  (forall ((@x0 Term))
   (! (= (Pulse.Checker.Prover.Pure_@_0 (Pulse.Checker.Prover.Pure @x0)) @x0)
    :pattern ((Pulse.Checker.Prover.Pure @x0))
    :qid projection_inverse_Pulse.Checker.Prover.Pure_@_0))
  :named projection_inverse_Pulse.Checker.Prover.Pure_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(51,4-51,11); use=Pulse.Checker.Prover.fst(51,4-51,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Checker.Prover.Unknown_@_0 (Pulse.Checker.Prover.Unknown @x0)) @x0)
    :pattern ((Pulse.Checker.Prover.Unknown @x0))
    :qid projection_inverse_Pulse.Checker.Prover.Unknown_@_0))
  :named projection_inverse_Pulse.Checker.Prover.Unknown_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Checker.Prover.WithPure_@_0 (Pulse.Checker.Prover.WithPure @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Checker.Prover.WithPure @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Checker.Prover.WithPure_@_0))
  :named projection_inverse_Pulse.Checker.Prover.WithPure_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Checker.Prover.WithPure_@_1 (Pulse.Checker.Prover.WithPure @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.Checker.Prover.WithPure @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Checker.Prover.WithPure_@_1))
  :named projection_inverse_Pulse.Checker.Prover.WithPure_@_1))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Checker.Prover.WithPure_@body (Pulse.Checker.Prover.WithPure @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.Checker.Prover.WithPure @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Checker.Prover.WithPure_@body))
  :named projection_inverse_Pulse.Checker.Prover.WithPure_@body))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Base.Mkbinder_@binder_attrs (Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Base.Mkbinder_@binder_attrs))
  :named projection_inverse_Pulse.Syntax.Base.Mkbinder_@binder_attrs))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Base.Mkbinder_@binder_ppname (Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Base.Mkbinder_@binder_ppname))
  :named projection_inverse_Pulse.Syntax.Base.Mkbinder_@binder_ppname))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Base.Mkbinder_@binder_ty (Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Base.Mkbinder_@binder_ty))
  :named projection_inverse_Pulse.Syntax.Base.Mkbinder_@binder_ty))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Base.Mkppname0_@name (Pulse.Syntax.Base.Mkppname0 @x0 @x1)) @x0)
    :pattern ((Pulse.Syntax.Base.Mkppname0 @x0 @x1))
    :qid projection_inverse_Pulse.Syntax.Base.Mkppname0_@name))
  :named projection_inverse_Pulse.Syntax.Base.Mkppname0_@name))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Base.Mkppname0_@range (Pulse.Syntax.Base.Mkppname0 @x0 @x1)) @x1)
    :pattern ((Pulse.Syntax.Base.Mkppname0 @x0 @x1))
    :qid projection_inverse_Pulse.Syntax.Base.Mkppname0_@range))
  :named projection_inverse_Pulse.Syntax.Base.Mkppname0_@range))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__Pure__item___0; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(46,4-46,8); use=Pulse.Checker.Prover.fst(46,4-46,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_259301b7fcc843f98be39354d43c326a)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Checker.Prover.slprop_view)
      ;; def=Pulse.Checker.Prover.fst(46,4-46,8); use=Pulse.Checker.Prover.fst(46,4-46,8)
      (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_Pure @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_259301b7fcc843f98be39354d43c326a))
    :qid refinement_interpretation_Tm_refine_259301b7fcc843f98be39354d43c326a))
  :named refinement_interpretation_Tm_refine_259301b7fcc843f98be39354d43c326a))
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
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__Pure__item___0; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Tm_refine_259301b7fcc843f98be39354d43c326a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_259301b7fcc843f98be39354d43c326a))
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
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,4-50,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Checker.Prover.Atom @x1 @x2 @x3 @x4)
      Pulse.Checker.Prover.slprop_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Checker.Prover.Atom @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Checker.Prover.Atom @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Checker.Prover.Atom @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.Checker.Prover.Atom @x1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Checker.Prover.Atom @x1 @x2 @x3 @x4)
       Pulse.Checker.Prover.slprop_view))
    :qid subterm_ordering_Pulse.Checker.Prover.Atom))
  :named subterm_ordering_Pulse.Checker.Prover.Atom))
; subterm ordering
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,4-49,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Checker.Prover.Exists @x1 @x2 @x3)
      Pulse.Checker.Prover.slprop_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Checker.Prover.Exists @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Checker.Prover.Exists @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Checker.Prover.Exists @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Checker.Prover.Exists @x1 @x2 @x3)
       Pulse.Checker.Prover.slprop_view))
    :qid subterm_ordering_Pulse.Checker.Prover.Exists))
  :named subterm_ordering_Pulse.Checker.Prover.Exists))
; subterm ordering
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(46,4-46,8); use=Pulse.Checker.Prover.fst(46,4-46,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.Pure @x1) Pulse.Checker.Prover.slprop_view)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Checker.Prover.Pure @x1))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.Pure @x1) Pulse.Checker.Prover.slprop_view))
    :qid subterm_ordering_Pulse.Checker.Prover.Pure))
  :named subterm_ordering_Pulse.Checker.Prover.Pure))
; subterm ordering
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(51,4-51,11); use=Pulse.Checker.Prover.fst(51,4-51,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.Unknown @x1) Pulse.Checker.Prover.slprop_view)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Checker.Prover.Unknown @x1))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Checker.Prover.Unknown @x1) Pulse.Checker.Prover.slprop_view))
    :qid subterm_ordering_Pulse.Checker.Prover.Unknown))
  :named subterm_ordering_Pulse.Checker.Prover.Unknown))
; subterm ordering
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Checker.Prover.WithPure @x1 @x2 @x3)
      Pulse.Checker.Prover.slprop_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Checker.Prover.WithPure @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Checker.Prover.WithPure @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Checker.Prover.WithPure @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Checker.Prover.WithPure @x1 @x2 @x3)
       Pulse.Checker.Prover.slprop_view))
    :qid subterm_ordering_Pulse.Checker.Prover.WithPure))
  :named subterm_ordering_Pulse.Checker.Prover.WithPure))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3) Pulse.Syntax.Base.binder)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3) Pulse.Syntax.Base.binder))
    :qid subterm_ordering_Pulse.Syntax.Base.Mkbinder))
  :named subterm_ordering_Pulse.Syntax.Base.Mkbinder))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkppname0 @x1 @x2) Pulse.Syntax.Base.ppname0)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Syntax.Base.Mkppname0 @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Syntax.Base.Mkppname0 @x1 @x2)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkppname0 @x1 @x2) Pulse.Syntax.Base.ppname0))
    :qid subterm_ordering_Pulse.Syntax.Base.Mkppname0))
  :named subterm_ordering_Pulse.Syntax.Base.Mkppname0))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! ;; def=FStar.Range.fsti(30,4-30,9); use=FStar.Range.fsti(30,4-30,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Range.range @u0) Prims.eqtype)
    :pattern ((FStar.Range.range @u0))
    :qid typing_FStar.Range.range))
  :named typing_FStar.Range.range))
; free var typing
;;; Fact-ids: Name FStar.Reflection.Typing.pp_name_t; Namespace FStar.Reflection.Typing
(assert
 (! (HasType FStar.Reflection.Typing.pp_name_t (Tm_type U_zero))
  :named typing_FStar.Reflection.Typing.pp_name_t))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.universe))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_Pure; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(46,4-46,8); use=Pulse.Checker.Prover.fst(46,4-46,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Checker.Prover.slprop_view)
     (HasType (Pulse.Checker.Prover.uu___is_Pure @x0) Prims.bool))
    :pattern ((Pulse.Checker.Prover.uu___is_Pure @x0))
    :qid typing_Pulse.Checker.Prover.uu___is_Pure))
  :named typing_Pulse.Checker.Prover.uu___is_Pure))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.ppname; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.ppname (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.ppname))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.range; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.range (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.range))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.slprop; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.slprop (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.slprop))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.term; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.term (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.term))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.universe; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.universe (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.universe))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Checker.Prover.slprop_view; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Pure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.WithPure; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.IsUnreachable; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Exists; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Atom; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Unknown; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Pulse.Checker.Prover.IsUnreachable@tok Pulse.Checker.Prover.slprop_view)
  :named typing_tok_Pulse.Checker.Prover.IsUnreachable@tok))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.slprop_view{Pure? _}).
;   (* - Could not prove post-condition *) ~(Pure? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Pure__item___0’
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
       (HasType @x0 Tm_refine_259301b7fcc843f98be39354d43c326a)
       ;; def=Pulse.Checker.Prover.fst(46,4-46,8); use=Pulse.Checker.Prover.fst(46,4-46,8)
       (not
        ;; def=Pulse.Checker.Prover.fst(46,4-46,8); use=Pulse.Checker.Prover.fst(46,4-46,8)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_Pure @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__Pure__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Checker.Prover.uu___is_WithPure (Term) Term)
(declare-fun Tm_refine_ebfe118d23bf00a3f8050808e3f4e63b () Term)
; Discriminator equation
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_WithPure; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Checker.Prover.uu___is_WithPure @x0)
     (BoxBool (is-Pulse.Checker.Prover.WithPure @x0)))
    :pattern ((Pulse.Checker.Prover.uu___is_WithPure @x0))
    :qid disc_equation_Pulse.Checker.Prover.WithPure))
  :named disc_equation_Pulse.Checker.Prover.WithPure))
; haseq for Tm_refine_ebfe118d23bf00a3f8050808e3f4e63b
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__WithPure__item___0; Namespace Pulse.Checker.Prover
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ebfe118d23bf00a3f8050808e3f4e63b))
   (Valid (Prims.hasEq U_zero Pulse.Checker.Prover.slprop_view)))
  :named haseqTm_refine_ebfe118d23bf00a3f8050808e3f4e63b))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__WithPure__item___0; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ebfe118d23bf00a3f8050808e3f4e63b)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Checker.Prover.slprop_view)
      ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
      (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_WithPure @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ebfe118d23bf00a3f8050808e3f4e63b))
    :qid refinement_interpretation_Tm_refine_ebfe118d23bf00a3f8050808e3f4e63b))
  :named refinement_interpretation_Tm_refine_ebfe118d23bf00a3f8050808e3f4e63b))
; refinement kinding
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__WithPure__item___0; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Tm_refine_ebfe118d23bf00a3f8050808e3f4e63b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ebfe118d23bf00a3f8050808e3f4e63b))
; free var typing
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_WithPure; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Checker.Prover.slprop_view)
     (HasType (Pulse.Checker.Prover.uu___is_WithPure @x0) Prims.bool))
    :pattern ((Pulse.Checker.Prover.uu___is_WithPure @x0))
    :qid typing_Pulse.Checker.Prover.uu___is_WithPure))
  :named typing_Pulse.Checker.Prover.uu___is_WithPure))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.slprop_view{WithPure? _}).
;   (* - Could not prove post-condition *) ~(WithPure? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__WithPure__item___0’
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
       (HasType @x0 Tm_refine_ebfe118d23bf00a3f8050808e3f4e63b)
       ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
       (not
        ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_WithPure @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__WithPure__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.slprop_view{WithPure? _}).
;   (* - Could not prove post-condition *) ~(WithPure? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__WithPure__item___1’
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
       (HasType @x0 Tm_refine_ebfe118d23bf00a3f8050808e3f4e63b)
       ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
       (not
        ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,4-47,12)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_WithPure @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__WithPure__item___1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.slprop_view{WithPure? _}).
;   (* - Could not prove post-condition *) ~(WithPure? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__WithPure__item__body’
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
       (HasType @x0 Tm_refine_ebfe118d23bf00a3f8050808e3f4e63b)
       ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,33-47,37)
       (not
        ;; def=Pulse.Checker.Prover.fst(47,4-47,12); use=Pulse.Checker.Prover.fst(47,33-47,37)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_WithPure @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__WithPure__item__body, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Checker.Prover.uu___is_Exists (Term) Term)
(declare-fun Tm_refine_d302f4459e3c38d5747ea24cd9c7d434 () Term)
; Discriminator equation
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_Exists; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,4-49,10)
  (forall ((@x0 Term))
   (! (= (Pulse.Checker.Prover.uu___is_Exists @x0) (BoxBool (is-Pulse.Checker.Prover.Exists @x0)))
    :pattern ((Pulse.Checker.Prover.uu___is_Exists @x0))
    :qid disc_equation_Pulse.Checker.Prover.Exists))
  :named disc_equation_Pulse.Checker.Prover.Exists))
; haseq for Tm_refine_d302f4459e3c38d5747ea24cd9c7d434
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__Exists__item__u; Namespace Pulse.Checker.Prover
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_d302f4459e3c38d5747ea24cd9c7d434))
   (Valid (Prims.hasEq U_zero Pulse.Checker.Prover.slprop_view)))
  :named haseqTm_refine_d302f4459e3c38d5747ea24cd9c7d434))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__Exists__item__u; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,4-49,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_d302f4459e3c38d5747ea24cd9c7d434)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Checker.Prover.slprop_view)
      ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,4-49,10)
      (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_Exists @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_d302f4459e3c38d5747ea24cd9c7d434))
    :qid refinement_interpretation_Tm_refine_d302f4459e3c38d5747ea24cd9c7d434))
  :named refinement_interpretation_Tm_refine_d302f4459e3c38d5747ea24cd9c7d434))
; refinement kinding
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__Exists__item__u; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Tm_refine_d302f4459e3c38d5747ea24cd9c7d434 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_d302f4459e3c38d5747ea24cd9c7d434))
; free var typing
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_Exists; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,4-49,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Checker.Prover.slprop_view)
     (HasType (Pulse.Checker.Prover.uu___is_Exists @x0) Prims.bool))
    :pattern ((Pulse.Checker.Prover.uu___is_Exists @x0))
    :qid typing_Pulse.Checker.Prover.uu___is_Exists))
  :named typing_Pulse.Checker.Prover.uu___is_Exists))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.slprop_view{Exists? _}).
;   (* - Could not prove post-condition *) ~(Exists? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Exists__item__u’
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
       (HasType @x0 Tm_refine_d302f4459e3c38d5747ea24cd9c7d434)
       ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,13-49,14)
       (not
        ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,13-49,14)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_Exists @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__Exists__item__u, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.slprop_view{Exists? _}).
;   (* - Could not prove post-condition *) ~(Exists? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Exists__item__b’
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
       (HasType @x0 Tm_refine_d302f4459e3c38d5747ea24cd9c7d434)
       ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,28-49,29)
       (not
        ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,28-49,29)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_Exists @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__Exists__item__b, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.slprop_view{Exists? _}).
;   (* - Could not prove post-condition *) ~(Exists? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Exists__item__body’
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
       (HasType @x0 Tm_refine_d302f4459e3c38d5747ea24cd9c7d434)
       ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,41-49,45)
       (not
        ;; def=Pulse.Checker.Prover.fst(49,4-49,10); use=Pulse.Checker.Prover.fst(49,41-49,45)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_Exists @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__Exists__item__body, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Checker.Prover.uu___is_Atom (Term) Term)
(declare-fun Tm_refine_0df0fefd041f701d4c1e8d0a9ea139ae () Term)
; Discriminator equation
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_Atom; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,4-50,8)
  (forall ((@x0 Term))
   (! (= (Pulse.Checker.Prover.uu___is_Atom @x0) (BoxBool (is-Pulse.Checker.Prover.Atom @x0)))
    :pattern ((Pulse.Checker.Prover.uu___is_Atom @x0))
    :qid disc_equation_Pulse.Checker.Prover.Atom))
  :named disc_equation_Pulse.Checker.Prover.Atom))
; haseq for Tm_refine_0df0fefd041f701d4c1e8d0a9ea139ae
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__Atom__item__head; Namespace Pulse.Checker.Prover
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0df0fefd041f701d4c1e8d0a9ea139ae))
   (Valid (Prims.hasEq U_zero Pulse.Checker.Prover.slprop_view)))
  :named haseqTm_refine_0df0fefd041f701d4c1e8d0a9ea139ae))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__Atom__item__head; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,4-50,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0df0fefd041f701d4c1e8d0a9ea139ae)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Checker.Prover.slprop_view)
      ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,4-50,8)
      (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_Atom @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0df0fefd041f701d4c1e8d0a9ea139ae))
    :qid refinement_interpretation_Tm_refine_0df0fefd041f701d4c1e8d0a9ea139ae))
  :named refinement_interpretation_Tm_refine_0df0fefd041f701d4c1e8d0a9ea139ae))
; refinement kinding
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__Atom__item__head; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Tm_refine_0df0fefd041f701d4c1e8d0a9ea139ae (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0df0fefd041f701d4c1e8d0a9ea139ae))
; free var typing
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_Atom; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,4-50,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Checker.Prover.slprop_view)
     (HasType (Pulse.Checker.Prover.uu___is_Atom @x0) Prims.bool))
    :pattern ((Pulse.Checker.Prover.uu___is_Atom @x0))
    :qid typing_Pulse.Checker.Prover.uu___is_Atom))
  :named typing_Pulse.Checker.Prover.uu___is_Atom))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.slprop_view{Atom? _}).
;   (* - Could not prove post-condition *) ~(Atom? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Atom__item__head’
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
       (HasType @x0 Tm_refine_0df0fefd041f701d4c1e8d0a9ea139ae)
       ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,11-50,15)
       (not
        ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,11-50,15)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_Atom @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__Atom__item__head, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.slprop_view{Atom? _}).
;   (* - Could not prove post-condition *) ~(Atom? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Atom__item__duplicable’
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
       (HasType @x0 Tm_refine_0df0fefd041f701d4c1e8d0a9ea139ae)
       ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,28-50,38)
       (not
        ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,28-50,38)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_Atom @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__Atom__item__duplicable, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.slprop_view{Atom? _}).
;   (* - Could not prove post-condition *) ~(Atom? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Atom__item__mkeys’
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
       (HasType @x0 Tm_refine_0df0fefd041f701d4c1e8d0a9ea139ae)
       ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,48-50,53)
       (not
        ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,48-50,53)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_Atom @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__Atom__item__mkeys, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.slprop_view{Atom? _}).
;   (* - Could not prove post-condition *) ~(Atom? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Atom__item__t’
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
       (HasType @x0 Tm_refine_0df0fefd041f701d4c1e8d0a9ea139ae)
       ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,77-50,78)
       (not
        ;; def=Pulse.Checker.Prover.fst(50,4-50,8); use=Pulse.Checker.Prover.fst(50,77-50,78)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_Atom @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__Atom__item__t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Checker.Prover.uu___is_Unknown (Term) Term)
(declare-fun Tm_refine_00aaf6f943dcdb3de07df4c0330d1b05 () Term)
; Discriminator equation
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(51,4-51,11); use=Pulse.Checker.Prover.fst(51,4-51,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Checker.Prover.uu___is_Unknown @x0) (BoxBool (is-Pulse.Checker.Prover.Unknown @x0)))
    :pattern ((Pulse.Checker.Prover.uu___is_Unknown @x0))
    :qid disc_equation_Pulse.Checker.Prover.Unknown))
  :named disc_equation_Pulse.Checker.Prover.Unknown))
; haseq for Tm_refine_00aaf6f943dcdb3de07df4c0330d1b05
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__Unknown__item___0; Namespace Pulse.Checker.Prover
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_00aaf6f943dcdb3de07df4c0330d1b05))
   (Valid (Prims.hasEq U_zero Pulse.Checker.Prover.slprop_view)))
  :named haseqTm_refine_00aaf6f943dcdb3de07df4c0330d1b05))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__Unknown__item___0; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(51,4-51,11); use=Pulse.Checker.Prover.fst(51,4-51,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_00aaf6f943dcdb3de07df4c0330d1b05)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Checker.Prover.slprop_view)
      ;; def=Pulse.Checker.Prover.fst(51,4-51,11); use=Pulse.Checker.Prover.fst(51,4-51,11)
      (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_Unknown @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_00aaf6f943dcdb3de07df4c0330d1b05))
    :qid refinement_interpretation_Tm_refine_00aaf6f943dcdb3de07df4c0330d1b05))
  :named refinement_interpretation_Tm_refine_00aaf6f943dcdb3de07df4c0330d1b05))
; refinement kinding
;;; Fact-ids: Name Pulse.Checker.Prover.__proj__Unknown__item___0; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Tm_refine_00aaf6f943dcdb3de07df4c0330d1b05 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_00aaf6f943dcdb3de07df4c0330d1b05))
; free var typing
;;; Fact-ids: Name Pulse.Checker.Prover.uu___is_Unknown; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(51,4-51,11); use=Pulse.Checker.Prover.fst(51,4-51,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Checker.Prover.slprop_view)
     (HasType (Pulse.Checker.Prover.uu___is_Unknown @x0) Prims.bool))
    :pattern ((Pulse.Checker.Prover.uu___is_Unknown @x0))
    :qid typing_Pulse.Checker.Prover.uu___is_Unknown))
  :named typing_Pulse.Checker.Prover.uu___is_Unknown))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: Pulse.Checker.Prover.slprop_view{Unknown? _}).
;   (* - Could not prove post-condition *) ~(Unknown? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Unknown__item___0’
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
       (HasType @x0 Tm_refine_00aaf6f943dcdb3de07df4c0330d1b05)
       ;; def=Pulse.Checker.Prover.fst(51,4-51,11); use=Pulse.Checker.Prover.fst(51,4-51,11)
       (not
        ;; def=Pulse.Checker.Prover.fst(51,4-51,11); use=Pulse.Checker.Prover.fst(51,4-51,11)
        (BoxBool_proj_0 (Pulse.Checker.Prover.uu___is_Unknown @x0))))
      label_1)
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

; QUERY ID: (Pulse.Checker.Prover.__proj__Unknown__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(push) ;; push{2
; Constructor
(declare-fun Pulse.Checker.Prover.EagerElim () Term)
; data constructor proxy: Pulse.Checker.Prover.EagerElim
(declare-fun Pulse.Checker.Prover.EagerElim@tok () Term)
; Constructor
(declare-fun Pulse.Checker.Prover.EagerIntro () Term)
; data constructor proxy: Pulse.Checker.Prover.EagerIntro
(declare-fun Pulse.Checker.Prover.EagerIntro@tok () Term)
; Constructor
(declare-fun Pulse.Checker.Prover.Intro () Term)
; data constructor proxy: Pulse.Checker.Prover.Intro
(declare-fun Pulse.Checker.Prover.Intro@tok () Term)
; Constructor
(declare-fun Pulse.Checker.Prover.Mkplem (Term Term Term Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.Mkplem_@plem_kind (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.Mkplem_@plem_lid (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.Mkplem_@plem_prop_head (Term) Term)
; Projector
(declare-fun Pulse.Checker.Prover.Mkplem_@plem_prop_idx (Term) Term)
; Constructor
(declare-fun Pulse.Checker.Prover.plem () Term)
; Constructor
(declare-fun Pulse.Checker.Prover.plem_kind_t () Term)
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.EagerElim ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 308) (= __@x0 Pulse.Checker.Prover.EagerElim)))
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.EagerIntro ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 310) (= __@x0 Pulse.Checker.Prover.EagerIntro)))
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.Intro ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 312) (= __@x0 Pulse.Checker.Prover.Intro)))
; Discriminator definition
(define-fun is-Pulse.Checker.Prover.Mkplem ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 335)
  (=
   __@x0
   (Pulse.Checker.Prover.Mkplem
    (Pulse.Checker.Prover.Mkplem_@plem_lid __@x0)
    (Pulse.Checker.Prover.Mkplem_@plem_kind __@x0)
    (Pulse.Checker.Prover.Mkplem_@plem_prop_head __@x0)
    (Pulse.Checker.Prover.Mkplem_@plem_prop_idx __@x0)))))
; Assumption: Pulse.Checker.Prover.plem_kind_t__uu___haseq
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t__uu___haseq; Namespace Pulse.Checker.Prover
(assert
 (! (Valid (Prims.hasEq U_zero Pulse.Checker.Prover.plem_kind_t))
  :named assumption_Pulse.Checker.Prover.plem_kind_t__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! (= 308 (Term_constr_id Pulse.Checker.Prover.EagerElim))
  :named constructor_distinct_Pulse.Checker.Prover.EagerElim))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! (= 310 (Term_constr_id Pulse.Checker.Prover.EagerIntro))
  :named constructor_distinct_Pulse.Checker.Prover.EagerIntro))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! (= 312 (Term_constr_id Pulse.Checker.Prover.Intro))
  :named constructor_distinct_Pulse.Checker.Prover.Intro))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.plem; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Mkplem; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(58,5-58,9); use=Pulse.Checker.Prover.fst(58,5-58,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 335 (Term_constr_id (Pulse.Checker.Prover.Mkplem @x0 @x1 @x2 @x3)))
    :pattern ((Pulse.Checker.Prover.Mkplem @x0 @x1 @x2 @x3))
    :qid constructor_distinct_Pulse.Checker.Prover.Mkplem))
  :named constructor_distinct_Pulse.Checker.Prover.Mkplem))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.plem; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Mkplem; Namespace Pulse.Checker.Prover
(assert
 (! (= 329 (Term_constr_id Pulse.Checker.Prover.plem))
  :named constructor_distinct_Pulse.Checker.Prover.plem))
; Constructor distinct
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! (= 302 (Term_constr_id Pulse.Checker.Prover.plem_kind_t))
  :named constructor_distinct_Pulse.Checker.Prover.plem_kind_t))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Checker.Prover.plem; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Mkplem; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(58,5-58,9); use=Pulse.Checker.Prover.fst(58,5-58,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Checker.Prover.Mkplem @x1 @x2 @x3 @x4)
      Pulse.Checker.Prover.plem)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value))
      (HasTypeFuel @u0 @x2 Pulse.Checker.Prover.plem_kind_t)
      (HasTypeFuel @u0 @x3 Pulse.Checker.Prover.head_id)
      (HasTypeFuel @u0 @x4 Prims.nat)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Checker.Prover.Mkplem @x1 @x2 @x3 @x4)
       Pulse.Checker.Prover.plem))
    :qid data_elim_Pulse.Checker.Prover.Mkplem))
  :named data_elim_Pulse.Checker.Prover.Mkplem))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(54,4-54,13); use=Pulse.Checker.Prover.fst(54,4-54,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Checker.Prover.EagerElim Pulse.Checker.Prover.plem_kind_t)
    :pattern ((HasTypeFuel @u0 Pulse.Checker.Prover.EagerElim Pulse.Checker.Prover.plem_kind_t))
    :qid data_typing_intro_Pulse.Checker.Prover.EagerElim@tok))
  :named data_typing_intro_Pulse.Checker.Prover.EagerElim@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(55,4-55,14); use=Pulse.Checker.Prover.fst(55,4-55,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Checker.Prover.EagerIntro Pulse.Checker.Prover.plem_kind_t)
    :pattern ((HasTypeFuel @u0 Pulse.Checker.Prover.EagerIntro Pulse.Checker.Prover.plem_kind_t))
    :qid data_typing_intro_Pulse.Checker.Prover.EagerIntro@tok))
  :named data_typing_intro_Pulse.Checker.Prover.EagerIntro@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(56,4-56,9); use=Pulse.Checker.Prover.fst(56,4-56,9)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Checker.Prover.Intro Pulse.Checker.Prover.plem_kind_t)
    :pattern ((HasTypeFuel @u0 Pulse.Checker.Prover.Intro Pulse.Checker.Prover.plem_kind_t))
    :qid data_typing_intro_Pulse.Checker.Prover.Intro@tok))
  :named data_typing_intro_Pulse.Checker.Prover.Intro@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Checker.Prover.plem; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Mkplem; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(58,5-58,9); use=Pulse.Checker.Prover.fst(58,5-58,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value))
      (HasTypeFuel @u0 @x2 Pulse.Checker.Prover.plem_kind_t)
      (HasTypeFuel @u0 @x3 Pulse.Checker.Prover.head_id)
      (HasTypeFuel @u0 @x4 Prims.nat))
     (HasTypeFuel @u0 (Pulse.Checker.Prover.Mkplem @x1 @x2 @x3 @x4) Pulse.Checker.Prover.plem))
    :pattern
     ((HasTypeFuel @u0 (Pulse.Checker.Prover.Mkplem @x1 @x2 @x3 @x4) Pulse.Checker.Prover.plem))
    :qid data_typing_intro_Pulse.Checker.Prover.Mkplem@tok))
  :named data_typing_intro_Pulse.Checker.Prover.Mkplem@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! (= Pulse.Checker.Prover.EagerElim@tok Pulse.Checker.Prover.EagerElim)
  :named equality_tok_Pulse.Checker.Prover.EagerElim@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! (= Pulse.Checker.Prover.EagerIntro@tok Pulse.Checker.Prover.EagerIntro)
  :named equality_tok_Pulse.Checker.Prover.EagerIntro@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! (= Pulse.Checker.Prover.Intro@tok Pulse.Checker.Prover.Intro)
  :named equality_tok_Pulse.Checker.Prover.Intro@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.Checker.Prover.plem; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Mkplem; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(58,5-58,9); use=Pulse.Checker.Prover.fst(58,5-58,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Pulse.Checker.Prover.plem) (is-Pulse.Checker.Prover.Mkplem @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Checker.Prover.plem))
    :qid fuel_guarded_inversion_Pulse.Checker.Prover.plem))
  :named fuel_guarded_inversion_Pulse.Checker.Prover.plem))
; inversion axiom
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(53,5-53,16); use=Pulse.Checker.Prover.fst(53,5-53,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.Checker.Prover.plem_kind_t)
     (or
      (is-Pulse.Checker.Prover.EagerElim @x1)
      (is-Pulse.Checker.Prover.EagerIntro @x1)
      (is-Pulse.Checker.Prover.Intro @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.Checker.Prover.plem_kind_t))
    :qid fuel_guarded_inversion_Pulse.Checker.Prover.plem_kind_t))
  :named fuel_guarded_inversion_Pulse.Checker.Prover.plem_kind_t))
;;; Fact-ids: Name Pulse.Checker.Prover.plem; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Mkplem; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Pulse.Checker.Prover.plem (Tm_type U_zero))
  :named kinding_Pulse.Checker.Prover.plem@tok))
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Pulse.Checker.Prover.plem_kind_t (Tm_type U_zero))
  :named kinding_Pulse.Checker.Prover.plem_kind_t@tok))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.plem; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Mkplem; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(58,5-58,9); use=Pulse.Checker.Prover.fst(58,5-58,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Checker.Prover.Mkplem_@plem_kind (Pulse.Checker.Prover.Mkplem @x0 @x1 @x2 @x3)) @x1)
    :pattern ((Pulse.Checker.Prover.Mkplem @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Checker.Prover.Mkplem_@plem_kind))
  :named projection_inverse_Pulse.Checker.Prover.Mkplem_@plem_kind))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.plem; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Mkplem; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(58,5-58,9); use=Pulse.Checker.Prover.fst(58,5-58,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Checker.Prover.Mkplem_@plem_lid (Pulse.Checker.Prover.Mkplem @x0 @x1 @x2 @x3)) @x0)
    :pattern ((Pulse.Checker.Prover.Mkplem @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Checker.Prover.Mkplem_@plem_lid))
  :named projection_inverse_Pulse.Checker.Prover.Mkplem_@plem_lid))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.plem; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Mkplem; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(58,5-58,9); use=Pulse.Checker.Prover.fst(58,5-58,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Checker.Prover.Mkplem_@plem_prop_head (Pulse.Checker.Prover.Mkplem @x0 @x1 @x2 @x3))
     @x2)
    :pattern ((Pulse.Checker.Prover.Mkplem @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Checker.Prover.Mkplem_@plem_prop_head))
  :named projection_inverse_Pulse.Checker.Prover.Mkplem_@plem_prop_head))
; Projection inverse
;;; Fact-ids: Name Pulse.Checker.Prover.plem; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Mkplem; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(58,5-58,9); use=Pulse.Checker.Prover.fst(58,5-58,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Checker.Prover.Mkplem_@plem_prop_idx (Pulse.Checker.Prover.Mkplem @x0 @x1 @x2 @x3))
     @x3)
    :pattern ((Pulse.Checker.Prover.Mkplem @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Checker.Prover.Mkplem_@plem_prop_idx))
  :named projection_inverse_Pulse.Checker.Prover.Mkplem_@plem_prop_idx))
; subterm ordering
;;; Fact-ids: Name Pulse.Checker.Prover.plem; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Mkplem; Namespace Pulse.Checker.Prover
(assert
 (! ;; def=Pulse.Checker.Prover.fst(58,5-58,9); use=Pulse.Checker.Prover.fst(58,5-58,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Checker.Prover.Mkplem @x1 @x2 @x3 @x4)
      Pulse.Checker.Prover.plem)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Checker.Prover.Mkplem @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Checker.Prover.Mkplem @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Checker.Prover.Mkplem @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.Checker.Prover.Mkplem @x1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Checker.Prover.Mkplem @x1 @x2 @x3 @x4)
       Pulse.Checker.Prover.plem))
    :qid subterm_ordering_Pulse.Checker.Prover.Mkplem))
  :named subterm_ordering_Pulse.Checker.Prover.Mkplem))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Pulse.Checker.Prover.EagerElim@tok Pulse.Checker.Prover.plem_kind_t)
  :named typing_tok_Pulse.Checker.Prover.EagerElim@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Pulse.Checker.Prover.EagerIntro@tok Pulse.Checker.Prover.plem_kind_t)
  :named typing_tok_Pulse.Checker.Prover.EagerIntro@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Checker.Prover.plem_kind_t; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerElim; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.EagerIntro; Namespace Pulse.Checker.Prover; Name Pulse.Checker.Prover.Intro; Namespace Pulse.Checker.Prover
(assert
 (! (HasType Pulse.Checker.Prover.Intro@tok Pulse.Checker.Prover.plem_kind_t)
  :named typing_tok_Pulse.Checker.Prover.Intro@tok))
(push) ;; push{3
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : Prims.hasEq Pulse.Checker.Prover.plem ==>
; (forall (plem_lid: FStar.Stubs.Reflection.Types.name)
;     (plem_kind: Pulse.Checker.Prover.plem_kind_t)
;     (plem_prop_head: Pulse.Checker.Prover.head_id)
;     (plem_prop_idx: Prims.nat).
;     Prims.hasEq FStar.Stubs.Reflection.Types.name /\ Prims.hasEq Pulse.Checker.Prover.plem_kind_t /\
;     Prims.hasEq Pulse.Checker.Prover.head_id /\ Prims.hasEq Prims.nat)
; Context: While encoding a query
; While typechecking the top-level declaration ‘type Pulse.Checker.Prover.plem’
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
   (implies
    ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(58,0-63,1)
    (Valid
     ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(58,0-63,1)
     (Prims.hasEq U_zero Pulse.Checker.Prover.plem))
    ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(58,0-63,1)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 (FStar.Stubs.Reflection.Types.name Dummy_value))
        (HasType @x1 Pulse.Checker.Prover.plem_kind_t)
        (HasType @x2 Pulse.Checker.Prover.head_id)
        (HasType @x3 Prims.nat))
       ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(58,0-63,1)
       (and
        ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(59,12-59,18)
        (or
         label_1
         ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(58,0-63,1)
         (Valid
          ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(58,0-63,1)
          (Prims.hasEq U_zero (FStar.Stubs.Reflection.Types.name Dummy_value))))
        ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(60,13-60,24)
        (or
         label_2
         ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(58,0-63,1)
         (Valid
          ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(58,0-63,1)
          (Prims.hasEq U_zero Pulse.Checker.Prover.plem_kind_t)))
        ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(61,18-61,25)
        (or
         label_3
         ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(58,0-63,1)
         (Valid
          ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(58,0-63,1)
          (Prims.hasEq U_zero Pulse.Checker.Prover.head_id)))
        ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(62,17-62,20)
        (or
         label_4
         ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(58,0-63,1)
         (Valid
          ;; def=Pulse.Checker.Prover.fst(58,0-63,1); use=Pulse.Checker.Prover.fst(58,0-63,1)
          (Prims.hasEq U_zero Prims.nat)))))
      :qid @query))))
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

; QUERY ID: (Pulse.Checker.Prover.plem, 1)
; STATUS: unsat
