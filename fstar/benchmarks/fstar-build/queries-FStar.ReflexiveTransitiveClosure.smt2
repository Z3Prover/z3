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
(declare-fun
 FStar.ReflexiveTransitiveClosure.Closure
 (Universe Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Closure_@0 (Term) Universe)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Closure_@_3 (Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Closure_@_4 (Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Closure_@a (Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Closure_@r (Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Closure_@x (Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Closure_@y (Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Closure_@z (Term) Term)
; Constructor
(declare-fun FStar.ReflexiveTransitiveClosure.Refl (Universe Term Term Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Refl_@0 (Term) Universe)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Refl_@a (Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Refl_@r (Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Refl_@x (Term) Term)
; Constructor
(declare-fun FStar.ReflexiveTransitiveClosure.Step (Universe Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Step_@0 (Term) Universe)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Step_@_2 (Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Step_@a (Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Step_@r (Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Step_@x (Term) Term)
; Projector
(declare-fun FStar.ReflexiveTransitiveClosure.Step_@y (Term) Term)
; Constructor
(declare-fun FStar.ReflexiveTransitiveClosure._closure (Universe Term Term Term Term) Term)
; token
(declare-fun FStar.ReflexiveTransitiveClosure._closure@tok (Universe) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.binrel (Universe Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.uu___is_Refl (Universe Term Term Term Term Term) Term)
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
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
; _: a -> _: a -> prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85 (Universe Term Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.ReflexiveTransitiveClosure.Closure ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 165)
  (=
   __@x0
   (FStar.ReflexiveTransitiveClosure.Closure
    (FStar.ReflexiveTransitiveClosure.Closure_@0 __@x0)
    (FStar.ReflexiveTransitiveClosure.Closure_@a __@x0)
    (FStar.ReflexiveTransitiveClosure.Closure_@r __@x0)
    (FStar.ReflexiveTransitiveClosure.Closure_@x __@x0)
    (FStar.ReflexiveTransitiveClosure.Closure_@y __@x0)
    (FStar.ReflexiveTransitiveClosure.Closure_@z __@x0)
    (FStar.ReflexiveTransitiveClosure.Closure_@_3 __@x0)
    (FStar.ReflexiveTransitiveClosure.Closure_@_4 __@x0)))))
; Discriminator definition
(define-fun is-FStar.ReflexiveTransitiveClosure.Refl ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 151)
  (=
   __@x0
   (FStar.ReflexiveTransitiveClosure.Refl
    (FStar.ReflexiveTransitiveClosure.Refl_@0 __@x0)
    (FStar.ReflexiveTransitiveClosure.Refl_@a __@x0)
    (FStar.ReflexiveTransitiveClosure.Refl_@r __@x0)
    (FStar.ReflexiveTransitiveClosure.Refl_@x __@x0)))))
; Discriminator definition
(define-fun is-FStar.ReflexiveTransitiveClosure.Step ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 158)
  (=
   __@x0
   (FStar.ReflexiveTransitiveClosure.Step
    (FStar.ReflexiveTransitiveClosure.Step_@0 __@x0)
    (FStar.ReflexiveTransitiveClosure.Step_@a __@x0)
    (FStar.ReflexiveTransitiveClosure.Step_@r __@x0)
    (FStar.ReflexiveTransitiveClosure.Step_@x __@x0)
    (FStar.ReflexiveTransitiveClosure.Step_@y __@x0)
    (FStar.ReflexiveTransitiveClosure.Step_@_2 __@x0)))))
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
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.binrel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(33,12-33,36); use=FStar.ReflexiveTransitiveClosure.fsti(33,22-33,36)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(33,12-33,36); use=FStar.ReflexiveTransitiveClosure.fsti(33,22-33,36)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(33,12-33,36); use=FStar.ReflexiveTransitiveClosure.fsti(33,22-33,36)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     165
     (Term_constr_id (FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.ReflexiveTransitiveClosure.Closure))
  :named constructor_distinct_FStar.ReflexiveTransitiveClosure.Closure))
; Constructor distinct
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 151 (Term_constr_id (FStar.ReflexiveTransitiveClosure.Refl @u0 @x1 @x2 @x3)))
    :pattern ((FStar.ReflexiveTransitiveClosure.Refl @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.ReflexiveTransitiveClosure.Refl))
  :named constructor_distinct_FStar.ReflexiveTransitiveClosure.Refl))
; Constructor distinct
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 158 (Term_constr_id (FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.ReflexiveTransitiveClosure.Step))
  :named constructor_distinct_FStar.ReflexiveTransitiveClosure.Step))
; Constructor distinct
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13); use=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 144 (Term_constr_id (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.ReflexiveTransitiveClosure._closure))
  :named constructor_distinct_FStar.ReflexiveTransitiveClosure._closure))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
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
      (FStar.ReflexiveTransitiveClosure.Closure @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.ReflexiveTransitiveClosure._closure @u1 @x9 @x10 @x11 @x12))
     (and
      (= @x6 @x12)
      (= @x4 @x11)
      (HasTypeFuel @u0 @x9 (Tm_type @u1))
      (HasTypeFuel @u0 @x10 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x9))
      (HasTypeFuel @u0 @x4 @x9)
      (HasTypeFuel @u0 @x5 @x9)
      (HasTypeFuel @u0 @x6 @x9)
      (HasTypeFuel @u0 @x7 (FStar.ReflexiveTransitiveClosure._closure @u1 @x9 @x10 @x4 @x5))
      (HasTypeFuel @u0 @x8 (FStar.ReflexiveTransitiveClosure._closure @u1 @x9 @x10 @x5 @x6))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.ReflexiveTransitiveClosure.Closure @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.ReflexiveTransitiveClosure._closure @u1 @x9 @x10 @x11 @x12)))
    :qid data_elim_FStar.ReflexiveTransitiveClosure.Closure))
  :named data_elim_FStar.ReflexiveTransitiveClosure.Closure))
; data constructor typing elim
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.ReflexiveTransitiveClosure.Refl @u1 @x2 @x3 @x4)
      (FStar.ReflexiveTransitiveClosure._closure @u1 @x5 @x6 @x7 @x8))
     (and
      (= @x4 @x8)
      (= @x4 @x7)
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x6 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x5))
      (HasTypeFuel @u0 @x4 @x5)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.ReflexiveTransitiveClosure.Refl @u1 @x2 @x3 @x4)
       (FStar.ReflexiveTransitiveClosure._closure @u1 @x5 @x6 @x7 @x8)))
    :qid data_elim_FStar.ReflexiveTransitiveClosure.Refl))
  :named data_elim_FStar.ReflexiveTransitiveClosure.Refl))
; data constructor typing elim
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.ReflexiveTransitiveClosure.Step @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.ReflexiveTransitiveClosure._closure @u1 @x7 @x8 @x9 @x10))
     (and
      (= @x5 @x10)
      (= @x4 @x9)
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x7))
      (HasTypeFuel @u0 @x4 @x7)
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 (Prims.squash (ApplyTT (ApplyTT @x8 @x4) @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.ReflexiveTransitiveClosure.Step @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.ReflexiveTransitiveClosure._closure @u1 @x7 @x8 @x9 @x10)))
    :qid data_elim_FStar.ReflexiveTransitiveClosure.Step))
  :named data_elim_FStar.ReflexiveTransitiveClosure.Step))
; data constructor typing intro
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2)
      (HasTypeFuel @u0 @x5 @x2)
      (HasTypeFuel @u0 @x6 @x2)
      (HasTypeFuel @u0 @x7 (FStar.ReflexiveTransitiveClosure._closure @u1 @x2 @x3 @x4 @x5))
      (HasTypeFuel @u0 @x8 (FStar.ReflexiveTransitiveClosure._closure @u1 @x2 @x3 @x5 @x6))
      (= @x4 @x9)
      (= @x6 @x10))
     (HasTypeFuel
      @u0
      (FStar.ReflexiveTransitiveClosure.Closure @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.ReflexiveTransitiveClosure._closure @u1 @x2 @x3 @x9 @x10)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.ReflexiveTransitiveClosure.Closure @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.ReflexiveTransitiveClosure._closure @u1 @x2 @x3 @x9 @x10)))
    :qid data_typing_intro_FStar.ReflexiveTransitiveClosure.Closure@tok))
  :named data_typing_intro_FStar.ReflexiveTransitiveClosure.Closure@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2)
      (= @x4 @x5)
      (= @x4 @x6))
     (HasTypeFuel
      @u0
      (FStar.ReflexiveTransitiveClosure.Refl @u1 @x2 @x3 @x4)
      (FStar.ReflexiveTransitiveClosure._closure @u1 @x2 @x3 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.ReflexiveTransitiveClosure.Refl @u1 @x2 @x3 @x4)
       (FStar.ReflexiveTransitiveClosure._closure @u1 @x2 @x3 @x5 @x6)))
    :qid data_typing_intro_FStar.ReflexiveTransitiveClosure.Refl@tok))
  :named data_typing_intro_FStar.ReflexiveTransitiveClosure.Refl@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2)
      (HasTypeFuel @u0 @x5 @x2)
      (HasTypeFuel @u0 @x6 (Prims.squash (ApplyTT (ApplyTT @x3 @x4) @x5)))
      (= @x4 @x7)
      (= @x5 @x8))
     (HasTypeFuel
      @u0
      (FStar.ReflexiveTransitiveClosure.Step @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.ReflexiveTransitiveClosure._closure @u1 @x2 @x3 @x7 @x8)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.ReflexiveTransitiveClosure.Step @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.ReflexiveTransitiveClosure._closure @u1 @x2 @x3 @x7 @x8)))
    :qid data_typing_intro_FStar.ReflexiveTransitiveClosure.Step@tok))
  :named data_typing_intro_FStar.ReflexiveTransitiveClosure.Step@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.uu___is_Refl; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.uu___is_Refl @u0 @x1 @x2 @x3 @x4 @x5)
     (BoxBool (is-FStar.ReflexiveTransitiveClosure.Refl @x5)))
    :pattern ((FStar.ReflexiveTransitiveClosure.uu___is_Refl @u0 @x1 @x2 @x3 @x4 @x5))
    :qid disc_equation_FStar.ReflexiveTransitiveClosure.Refl))
  :named disc_equation_FStar.ReflexiveTransitiveClosure.Refl))
; Equation for FStar.ReflexiveTransitiveClosure.binrel
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.binrel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(33,4-33,10); use=FStar.ReflexiveTransitiveClosure.fsti(33,4-33,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)
     (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
    :qid equation_FStar.ReflexiveTransitiveClosure.binrel))
  :named equation_FStar.ReflexiveTransitiveClosure.binrel))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; fresh token
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! (forall ((@u0 Universe))
   (! (= 145 (Term_constr_id (FStar.ReflexiveTransitiveClosure._closure@tok @u0)))
    :pattern ((FStar.ReflexiveTransitiveClosure._closure@tok @u0))
    :qid fresh_token_FStar.ReflexiveTransitiveClosure._closure@tok))
  :named fresh_token_FStar.ReflexiveTransitiveClosure._closure@tok))
; inversion axiom
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13); use=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.ReflexiveTransitiveClosure._closure @u2 @x3 @x4 @x5 @x6))
     (or
      (and
       (is-FStar.ReflexiveTransitiveClosure.Refl @x1)
       (= @u2 (FStar.ReflexiveTransitiveClosure.Refl_@0 @x1))
       (= @x3 (FStar.ReflexiveTransitiveClosure.Refl_@a @x1))
       (= @x4 (FStar.ReflexiveTransitiveClosure.Refl_@r @x1))
       (= @x5 (FStar.ReflexiveTransitiveClosure.Refl_@x @x1))
       (= @x6 (FStar.ReflexiveTransitiveClosure.Refl_@x @x1)))
      (and
       (is-FStar.ReflexiveTransitiveClosure.Step @x1)
       (= @u2 (FStar.ReflexiveTransitiveClosure.Step_@0 @x1))
       (= @x3 (FStar.ReflexiveTransitiveClosure.Step_@a @x1))
       (= @x4 (FStar.ReflexiveTransitiveClosure.Step_@r @x1))
       (= @x5 (FStar.ReflexiveTransitiveClosure.Step_@x @x1))
       (= @x6 (FStar.ReflexiveTransitiveClosure.Step_@y @x1)))
      (and
       (is-FStar.ReflexiveTransitiveClosure.Closure @x1)
       (= @u2 (FStar.ReflexiveTransitiveClosure.Closure_@0 @x1))
       (= @x3 (FStar.ReflexiveTransitiveClosure.Closure_@a @x1))
       (= @x4 (FStar.ReflexiveTransitiveClosure.Closure_@r @x1))
       (= @x5 (FStar.ReflexiveTransitiveClosure.Closure_@x @x1))
       (= @x6 (FStar.ReflexiveTransitiveClosure.Closure_@z @x1)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) @x1 (FStar.ReflexiveTransitiveClosure._closure @u2 @x3 @x4 @x5 @x6)))
    :qid fuel_guarded_inversion_FStar.ReflexiveTransitiveClosure._closure))
  :named fuel_guarded_inversion_FStar.ReflexiveTransitiveClosure._closure))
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
; haseq for Tm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Refl__item__x; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85))
  :named haseqTm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85))
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! (and
   ;; def=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13); use=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.ReflexiveTransitiveClosure._closure@tok @u0))
     :pattern ((FStar.ReflexiveTransitiveClosure._closure@tok @u0))
     :qid kinding_FStar.ReflexiveTransitiveClosure._closure@tok))
   ;; def=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13); use=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.ReflexiveTransitiveClosure._closure@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.ReflexiveTransitiveClosure._closure@tok @u0) @x1))
     :qid kinding_FStar.ReflexiveTransitiveClosure._closure@tok.1))
   ;; def=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13); use=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure@tok @u0) @x1) @x2))
     :pattern ((ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure@tok @u0) @x1) @x2))
     :qid kinding_FStar.ReflexiveTransitiveClosure._closure@tok.2))
   ;; def=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13); use=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (IsTotFun
      (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure@tok @u0) @x1) @x2) @x3))
     :pattern
      ((ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure@tok @u0) @x1) @x2) @x3))
     :qid kinding_FStar.ReflexiveTransitiveClosure._closure@tok.3))
   ;; def=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13); use=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x1 (Tm_type @u0))
       (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
       (HasType @x3 @x1)
       (HasType @x4 @x1))
      (HasType (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
     :pattern ((FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4))
     :qid kinding_FStar.ReflexiveTransitiveClosure._closure@tok.4)))
  :named kinding_FStar.ReflexiveTransitiveClosure._closure@tok))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.binrel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(33,12-33,36); use=FStar.ReflexiveTransitiveClosure.fsti(33,22-33,36)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Closure_@0
      (FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @u0)
    :pattern ((FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@0))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@0))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Closure_@_3
      (FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x6)
    :pattern ((FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@_3))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Closure_@_4
      (FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x7)
    :pattern ((FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@_4))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@_4))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Closure_@a
      (FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x1)
    :pattern ((FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@a))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@a))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Closure_@r
      (FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x2)
    :pattern ((FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@r))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@r))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Closure_@x
      (FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x3)
    :pattern ((FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@x))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@x))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Closure_@y
      (FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x4)
    :pattern ((FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@y))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@y))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Closure_@z
      (FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x5)
    :pattern ((FStar.ReflexiveTransitiveClosure.Closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@z))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Closure_@z))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Refl_@0
      (FStar.ReflexiveTransitiveClosure.Refl @u0 @x1 @x2 @x3))
     @u0)
    :pattern ((FStar.ReflexiveTransitiveClosure.Refl @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Refl_@0))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Refl_@0))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Refl_@a
      (FStar.ReflexiveTransitiveClosure.Refl @u0 @x1 @x2 @x3))
     @x1)
    :pattern ((FStar.ReflexiveTransitiveClosure.Refl @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Refl_@a))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Refl_@a))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Refl_@r
      (FStar.ReflexiveTransitiveClosure.Refl @u0 @x1 @x2 @x3))
     @x2)
    :pattern ((FStar.ReflexiveTransitiveClosure.Refl @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Refl_@r))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Refl_@r))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Refl_@x
      (FStar.ReflexiveTransitiveClosure.Refl @u0 @x1 @x2 @x3))
     @x3)
    :pattern ((FStar.ReflexiveTransitiveClosure.Refl @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Refl_@x))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Refl_@x))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Step_@0
      (FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5))
     @u0)
    :pattern ((FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Step_@0))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Step_@0))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Step_@_2
      (FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Step_@_2))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Step_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Step_@a
      (FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5))
     @x1)
    :pattern ((FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Step_@a))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Step_@a))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Step_@r
      (FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5))
     @x2)
    :pattern ((FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Step_@r))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Step_@r))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Step_@x
      (FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5))
     @x3)
    :pattern ((FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Step_@x))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Step_@x))
; Projection inverse
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.Step_@y
      (FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5))
     @x4)
    :pattern ((FStar.ReflexiveTransitiveClosure.Step @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.ReflexiveTransitiveClosure.Step_@y))
  :named projection_inverse_FStar.ReflexiveTransitiveClosure.Step_@y))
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
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Refl__item__x; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ReflexiveTransitiveClosure._closure @u2 @x3 @x4 @x5 @x6))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
      (BoxBool_proj_0 (FStar.ReflexiveTransitiveClosure.uu___is_Refl @u2 @x3 @x4 @x5 @x6 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85))
  :named refinement_interpretation_Tm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85))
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
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Refl__item__x; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85))
  :named refinement_kinding_Tm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85))
; subterm ordering
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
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
      (FStar.ReflexiveTransitiveClosure.Closure @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.ReflexiveTransitiveClosure._closure @u1 @x9 @x10 @x11 @x12))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.ReflexiveTransitiveClosure.Closure @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.ReflexiveTransitiveClosure.Closure @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.ReflexiveTransitiveClosure.Closure @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.ReflexiveTransitiveClosure.Closure @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.ReflexiveTransitiveClosure.Closure @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.ReflexiveTransitiveClosure.Closure @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.ReflexiveTransitiveClosure._closure @u1 @x9 @x10 @x11 @x12)))
    :qid subterm_ordering_FStar.ReflexiveTransitiveClosure.Closure))
  :named subterm_ordering_FStar.ReflexiveTransitiveClosure.Closure))
; subterm ordering
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.ReflexiveTransitiveClosure.Refl @u1 @x2 @x3 @x4)
      (FStar.ReflexiveTransitiveClosure._closure @u1 @x5 @x6 @x7 @x8))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x4
       (FStar.ReflexiveTransitiveClosure.Refl @u1 @x2 @x3 @x4))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.ReflexiveTransitiveClosure.Refl @u1 @x2 @x3 @x4)
       (FStar.ReflexiveTransitiveClosure._closure @u1 @x5 @x6 @x7 @x8)))
    :qid subterm_ordering_FStar.ReflexiveTransitiveClosure.Refl))
  :named subterm_ordering_FStar.ReflexiveTransitiveClosure.Refl))
; subterm ordering
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.ReflexiveTransitiveClosure.Step @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.ReflexiveTransitiveClosure._closure @u1 @x7 @x8 @x9 @x10))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.ReflexiveTransitiveClosure.Step @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.ReflexiveTransitiveClosure.Step @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.ReflexiveTransitiveClosure.Step @u1 @x2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.ReflexiveTransitiveClosure.Step @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.ReflexiveTransitiveClosure._closure @u1 @x7 @x8 @x9 @x10)))
    :qid subterm_ordering_FStar.ReflexiveTransitiveClosure.Step))
  :named subterm_ordering_FStar.ReflexiveTransitiveClosure.Step))
; name-token correspondence
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Refl; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Step; Namespace FStar.ReflexiveTransitiveClosure; Name FStar.ReflexiveTransitiveClosure.Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13); use=FStar.ReflexiveTransitiveClosure.fst(23,5-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure@tok @u0) @x1) @x2) @x3)
      @x4)
     (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure@tok @u0) @x1) @x2) @x3)
       @x4))
    :pattern ((FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.ReflexiveTransitiveClosure._closure@tok))
  :named token_correspondence_FStar.ReflexiveTransitiveClosure._closure@tok))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.binrel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(33,4-33,10); use=FStar.ReflexiveTransitiveClosure.fsti(33,4-33,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
    :qid typing_FStar.ReflexiveTransitiveClosure.binrel))
  :named typing_FStar.ReflexiveTransitiveClosure.binrel))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.uu___is_Refl; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4)))
     (HasType (FStar.ReflexiveTransitiveClosure.uu___is_Refl @u0 @x1 @x2 @x3 @x4 @x5) Prims.bool))
    :pattern ((FStar.ReflexiveTransitiveClosure.uu___is_Refl @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.ReflexiveTransitiveClosure.uu___is_Refl))
  :named typing_FStar.ReflexiveTransitiveClosure.uu___is_Refl))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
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
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.ReflexiveTransitiveClosure._closure r _ _ {Refl? _}).
;   (* - Could not prove post-condition *) ~(Refl? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Refl__item__x’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_d51d5ca55bb22cb7b6e29a1f4a747f85 a @x0 @x1 @x2 @x3))
       ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,8-24,9)
       (not
        ;; def=FStar.ReflexiveTransitiveClosure.fst(24,2-24,6); use=FStar.ReflexiveTransitiveClosure.fst(24,8-24,9)
        (BoxBool_proj_0 (FStar.ReflexiveTransitiveClosure.uu___is_Refl a @x0 @x1 @x2 @x3 @x4))))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.__proj__Refl__item__x, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.ReflexiveTransitiveClosure.uu___is_Step (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_396facd0336b53561f21830b4e65b12e (Universe Term Term Term Term) Term)
; Discriminator equation
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.uu___is_Step; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.uu___is_Step @u0 @x1 @x2 @x3 @x4 @x5)
     (BoxBool (is-FStar.ReflexiveTransitiveClosure.Step @x5)))
    :pattern ((FStar.ReflexiveTransitiveClosure.uu___is_Step @u0 @x1 @x2 @x3 @x4 @x5))
    :qid disc_equation_FStar.ReflexiveTransitiveClosure.Step))
  :named disc_equation_FStar.ReflexiveTransitiveClosure.Step))
; haseq for Tm_refine_396facd0336b53561f21830b4e65b12e
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Step__item__x; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_396facd0336b53561f21830b4e65b12e @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_396facd0336b53561f21830b4e65b12e @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_396facd0336b53561f21830b4e65b12e))
  :named haseqTm_refine_396facd0336b53561f21830b4e65b12e))
; refinement_interpretation
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Step__item__x; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_396facd0336b53561f21830b4e65b12e @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ReflexiveTransitiveClosure._closure @u2 @x3 @x4 @x5 @x6))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
      (BoxBool_proj_0 (FStar.ReflexiveTransitiveClosure.uu___is_Step @u2 @x3 @x4 @x5 @x6 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_396facd0336b53561f21830b4e65b12e @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_396facd0336b53561f21830b4e65b12e))
  :named refinement_interpretation_Tm_refine_396facd0336b53561f21830b4e65b12e))
; refinement kinding
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Step__item__x; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_396facd0336b53561f21830b4e65b12e @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_396facd0336b53561f21830b4e65b12e @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_396facd0336b53561f21830b4e65b12e))
  :named refinement_kinding_Tm_refine_396facd0336b53561f21830b4e65b12e))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.uu___is_Step; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4)))
     (HasType (FStar.ReflexiveTransitiveClosure.uu___is_Step @u0 @x1 @x2 @x3 @x4 @x5) Prims.bool))
    :pattern ((FStar.ReflexiveTransitiveClosure.uu___is_Step @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.ReflexiveTransitiveClosure.uu___is_Step))
  :named typing_FStar.ReflexiveTransitiveClosure.uu___is_Step))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.ReflexiveTransitiveClosure._closure r _ _ {Step? _}).
;   (* - Could not prove post-condition *) ~(Step? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Step__item__x’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_396facd0336b53561f21830b4e65b12e a @x0 @x1 @x2 @x3))
       ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,8-25,9)
       (not
        ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,8-25,9)
        (BoxBool_proj_0 (FStar.ReflexiveTransitiveClosure.uu___is_Step a @x0 @x1 @x2 @x3 @x4))))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.__proj__Step__item__x, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.ReflexiveTransitiveClosure._closure r _ _ {Step? _}).
;   (* - Could not prove post-condition *) ~(Step? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Step__item__y’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_396facd0336b53561f21830b4e65b12e a @x0 @x1 @x2 @x3))
       ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,15-25,16)
       (not
        ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,15-25,16)
        (BoxBool_proj_0 (FStar.ReflexiveTransitiveClosure.uu___is_Step a @x0 @x1 @x2 @x3 @x4))))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.__proj__Step__item__y, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.ReflexiveTransitiveClosure.__proj__Step__item__x
 (Universe Term Term Term Term Term)
 Term)
; Projector equation
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Step__item__x; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,8-25,9); use=FStar.ReflexiveTransitiveClosure.fst(25,8-25,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.__proj__Step__item__x @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.ReflexiveTransitiveClosure.Step_@x @x5))
    :pattern ((FStar.ReflexiveTransitiveClosure.__proj__Step__item__x @u0 @x1 @x2 @x3 @x4 @x5))
    :qid proj_equation_FStar.ReflexiveTransitiveClosure.Step_@x))
  :named proj_equation_FStar.ReflexiveTransitiveClosure.Step_@x))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Step__item__x; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(25,8-25,9); use=FStar.ReflexiveTransitiveClosure.fst(25,8-25,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 (Tm_refine_396facd0336b53561f21830b4e65b12e @u0 @x1 @x2 @x3 @x4)))
     (HasType (FStar.ReflexiveTransitiveClosure.__proj__Step__item__x @u0 @x1 @x2 @x3 @x4 @x5) @x1))
    :pattern ((FStar.ReflexiveTransitiveClosure.__proj__Step__item__x @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.ReflexiveTransitiveClosure.__proj__Step__item__x))
  :named typing_FStar.ReflexiveTransitiveClosure.__proj__Step__item__x))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.ReflexiveTransitiveClosure._closure r _ _ {Step? _}).
;   (* - Could not prove post-condition *)
;   (~(Step? projectee) ==> Prims.l_False) /\
;   (forall (b: a) (b: a) (b: Prims.squash (r b b)).
;       projectee == FStar.ReflexiveTransitiveClosure.Step b b b ==>
;       (forall (b: Prims.squash (r b b))
;           (any_result: FStar.ReflexiveTransitiveClosure._closure r b b).
;           FStar.ReflexiveTransitiveClosure.Step b b b == any_result ==>
;           b == _ /\ b == _ /\ Step? (FStar.ReflexiveTransitiveClosure.Step b b b) /\
;           (forall (return_val: _: FStar.ReflexiveTransitiveClosure._closure r _ _ {Step? _}).
;               return_val == FStar.ReflexiveTransitiveClosure.Step b b b ==>
;               FStar.ReflexiveTransitiveClosure.Step b b b == return_val ==>
;               (forall (any_result: a).
;                   (FStar.ReflexiveTransitiveClosure.Step b b b).x == any_result ==>
;                   (forall (b: Prims.squash (r b b))
;                       (any_result: FStar.ReflexiveTransitiveClosure._closure r b b).
;                       FStar.ReflexiveTransitiveClosure.Step b b b == any_result ==>
;                       b == _ /\ b == _ /\ Step? (FStar.ReflexiveTransitiveClosure.Step b b b))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Step__item___2’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_396facd0336b53561f21830b4e65b12e a @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
      (and
       (implies
        ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
        (not
         ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
         (BoxBool_proj_0 (FStar.ReflexiveTransitiveClosure.uu___is_Step a @x0 @x1 @x2 @x3 @x4)))
        label_1)
       ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 @x0)
          ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 @x0)
             ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Prims.squash (ApplyTT (ApplyTT @x1 @x5) @x6)))
                 ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                 (= @x4 (FStar.ReflexiveTransitiveClosure.Step a @x0 @x1 @x5 @x6 @x7)))
                ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType @x8 (Prims.squash (ApplyTT (ApplyTT @x1 @x5) @x6)))
                   ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x5 @x6))
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,9)
                       (= (FStar.ReflexiveTransitiveClosure.Step a @x0 @x1 @x5 @x6 @x7) @x9))
                      ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                      (and
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                       (or
                        label_2
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                        (= @x5 @x2))
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                       (or
                        label_3
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                        (= @x6 @x3))
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                       (or
                        label_4
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                        (BoxBool_proj_0
                         (FStar.ReflexiveTransitiveClosure.uu___is_Step
                          a
                          @x0
                          @x1
                          @x2
                          @x3
                          (FStar.ReflexiveTransitiveClosure.Step a @x0 @x1 @x5 @x6 @x7))))
                       ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                       (forall ((@x10 Term))
                        (! (implies
                          (and
                           (HasType
                            @x10
                            (Tm_refine_396facd0336b53561f21830b4e65b12e a @x0 @x1 @x2 @x3))
                           ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                           (= @x10 (FStar.ReflexiveTransitiveClosure.Step a @x0 @x1 @x5 @x6 @x7))
                           ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                           (= (FStar.ReflexiveTransitiveClosure.Step a @x0 @x1 @x5 @x6 @x7) @x10))
                          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                          (forall ((@x11 Term))
                           (! (implies
                             (and
                              (HasType @x11 @x0)
                              (=
                               (FStar.ReflexiveTransitiveClosure.__proj__Step__item__x
                                a
                                @x0
                                @x1
                                @x2
                                @x3
                                (FStar.ReflexiveTransitiveClosure.Step a @x0 @x1 @x5 @x6 @x7))
                               @x11))
                             ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                             (forall ((@x12 Term))
                              (! (implies
                                (HasType @x12 (Prims.squash (ApplyTT (ApplyTT @x1 @x5) @x6)))
                                ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                (forall ((@x13 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x13
                                     (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x5 @x6))
                                    ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,16)
                                    (=
                                     (FStar.ReflexiveTransitiveClosure.Step a @x0 @x1 @x5 @x6 @x7)
                                     @x13))
                                   ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                                   (and
                                    ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                                    (or
                                     label_5
                                     ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                                     (= @x5 @x2))
                                    ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                                    (or
                                     label_6
                                     ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                                     (= @x6 @x3))
                                    ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                                    (or
                                     label_7
                                     ;; def=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6); use=FStar.ReflexiveTransitiveClosure.fst(25,2-25,6)
                                     (BoxBool_proj_0
                                      (FStar.ReflexiveTransitiveClosure.uu___is_Step
                                       a
                                       @x0
                                       @x1
                                       @x2
                                       @x3
                                       (FStar.ReflexiveTransitiveClosure.Step a @x0 @x1 @x5 @x6 @x7))))))
                                  :qid @query.9)))
                               :qid @query.8)))
                            :qid @query.7)))
                         :qid @query.6))))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))))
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
(echo "label_7")
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ReflexiveTransitiveClosure.__proj__Step__item___2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.ReflexiveTransitiveClosure.uu___is_Closure
 (Universe Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 (Universe Term Term Term Term) Term)
; Discriminator equation
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.uu___is_Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.uu___is_Closure @u0 @x1 @x2 @x3 @x4 @x5)
     (BoxBool (is-FStar.ReflexiveTransitiveClosure.Closure @x5)))
    :pattern ((FStar.ReflexiveTransitiveClosure.uu___is_Closure @u0 @x1 @x2 @x3 @x4 @x5))
    :qid disc_equation_FStar.ReflexiveTransitiveClosure.Closure))
  :named disc_equation_FStar.ReflexiveTransitiveClosure.Closure))
; haseq for Tm_refine_2e60a733a0f64fa46bb700f635d1aa75
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_2e60a733a0f64fa46bb700f635d1aa75))
  :named haseqTm_refine_2e60a733a0f64fa46bb700f635d1aa75))
; refinement_interpretation
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ReflexiveTransitiveClosure._closure @u2 @x3 @x4 @x5 @x6))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
      (BoxBool_proj_0 (FStar.ReflexiveTransitiveClosure.uu___is_Closure @u2 @x3 @x4 @x5 @x6 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_2e60a733a0f64fa46bb700f635d1aa75))
  :named refinement_interpretation_Tm_refine_2e60a733a0f64fa46bb700f635d1aa75))
; refinement kinding
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_2e60a733a0f64fa46bb700f635d1aa75))
  :named refinement_kinding_Tm_refine_2e60a733a0f64fa46bb700f635d1aa75))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.uu___is_Closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4)))
     (HasType (FStar.ReflexiveTransitiveClosure.uu___is_Closure @u0 @x1 @x2 @x3 @x4 @x5) Prims.bool))
    :pattern ((FStar.ReflexiveTransitiveClosure.uu___is_Closure @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.ReflexiveTransitiveClosure.uu___is_Closure))
  :named typing_FStar.ReflexiveTransitiveClosure.uu___is_Closure))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.ReflexiveTransitiveClosure._closure r _ _ {Closure? _}).
;   (* - Could not prove post-condition *) ~(Closure? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Closure__item__x’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 a @x0 @x1 @x2 @x3))
       ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,11-26,12)
       (not
        ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,11-26,12)
        (BoxBool_proj_0 (FStar.ReflexiveTransitiveClosure.uu___is_Closure a @x0 @x1 @x2 @x3 @x4))))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.ReflexiveTransitiveClosure._closure r _ _ {Closure? _}).
;   (* - Could not prove post-condition *) ~(Closure? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Closure__item__y’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 a @x0 @x1 @x2 @x3))
       ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,18-26,19)
       (not
        ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,18-26,19)
        (BoxBool_proj_0 (FStar.ReflexiveTransitiveClosure.uu___is_Closure a @x0 @x1 @x2 @x3 @x4))))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.__proj__Closure__item__y, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.ReflexiveTransitiveClosure._closure r _ _ {Closure? _}).
;   (* - Could not prove post-condition *) ~(Closure? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Closure__item__z’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 a @x0 @x1 @x2 @x3))
       ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,25-26,26)
       (not
        ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,25-26,26)
        (BoxBool_proj_0 (FStar.ReflexiveTransitiveClosure.uu___is_Closure a @x0 @x1 @x2 @x3 @x4))))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.__proj__Closure__item__z, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x
 (Universe Term Term Term Term Term)
 Term)
; Projector equation
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,11-26,12); use=FStar.ReflexiveTransitiveClosure.fst(26,11-26,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.ReflexiveTransitiveClosure.Closure_@x @x5))
    :pattern ((FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x @u0 @x1 @x2 @x3 @x4 @x5))
    :qid proj_equation_FStar.ReflexiveTransitiveClosure.Closure_@x))
  :named proj_equation_FStar.ReflexiveTransitiveClosure.Closure_@x))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,11-26,12); use=FStar.ReflexiveTransitiveClosure.fst(26,11-26,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 @u0 @x1 @x2 @x3 @x4)))
     (HasType
      (FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x @u0 @x1 @x2 @x3 @x4 @x5)
      @x1))
    :pattern ((FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x))
  :named typing_FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.ReflexiveTransitiveClosure._closure r _ _ {Closure? _}).
;   (* - Could not prove post-condition *)
;   (~(Closure? projectee) ==> Prims.l_False) /\
;   (forall (b: a)
;       (b: a)
;       (b: a)
;       (b: FStar.ReflexiveTransitiveClosure._closure r b b)
;       (b: FStar.ReflexiveTransitiveClosure._closure r b b).
;       projectee == FStar.ReflexiveTransitiveClosure.Closure b b b b b ==>
;       b == _ /\ b == _ /\ Closure? (FStar.ReflexiveTransitiveClosure.Closure b b b b b) /\
;       (forall (return_val: _: FStar.ReflexiveTransitiveClosure._closure r _ _ {Closure? _}).
;           return_val == FStar.ReflexiveTransitiveClosure.Closure b b b b b ==>
;           (forall (any_result: a).
;               (FStar.ReflexiveTransitiveClosure.Closure b b b b b).x == any_result ==>
;               b == _ /\ b == _ /\ Closure? (FStar.ReflexiveTransitiveClosure.Closure b b b b b))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Closure__item___3’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 a @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
      (and
       (implies
        ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
        (not
         ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
         (BoxBool_proj_0 (FStar.ReflexiveTransitiveClosure.uu___is_Closure a @x0 @x1 @x2 @x3 @x4)))
        label_1)
       ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 @x0)
          ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 @x0)
             ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
             (forall ((@x7 Term))
              (! (implies
                (HasType @x7 @x0)
                ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType @x8 (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x5 @x6))
                   ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x6 @x7))
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                       (=
                        @x4
                        (FStar.ReflexiveTransitiveClosure.Closure a @x0 @x1 @x5 @x6 @x7 @x8 @x9)))
                      ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                      (and
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                       (or
                        label_2
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                        (= @x5 @x2))
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                       (or
                        label_3
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                        (= @x7 @x3))
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                       (or
                        label_4
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                        (BoxBool_proj_0
                         (FStar.ReflexiveTransitiveClosure.uu___is_Closure
                          a
                          @x0
                          @x1
                          @x2
                          @x3
                          (FStar.ReflexiveTransitiveClosure.Closure a @x0 @x1 @x5 @x6 @x7 @x8 @x9))))
                       ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                       (forall ((@x10 Term))
                        (! (implies
                          (and
                           (HasType
                            @x10
                            (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 a @x0 @x1 @x2 @x3))
                           ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                           (=
                            @x10
                            (FStar.ReflexiveTransitiveClosure.Closure a @x0 @x1 @x5 @x6 @x7 @x8 @x9)))
                          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                          (forall ((@x11 Term))
                           (! (implies
                             (and
                              (HasType @x11 @x0)
                              (=
                               (FStar.ReflexiveTransitiveClosure.__proj__Closure__item__x
                                a
                                @x0
                                @x1
                                @x2
                                @x3
                                (FStar.ReflexiveTransitiveClosure.Closure
                                 a
                                 @x0
                                 @x1
                                 @x5
                                 @x6
                                 @x7
                                 @x8
                                 @x9))
                               @x11))
                             ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                             (and
                              ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                              (or
                               label_5
                               ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                               (= @x5 @x2))
                              ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                              (or
                               label_6
                               ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                               (= @x7 @x3))
                              ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                              (or
                               label_7
                               ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                               (BoxBool_proj_0
                                (FStar.ReflexiveTransitiveClosure.uu___is_Closure
                                 a
                                 @x0
                                 @x1
                                 @x2
                                 @x3
                                 (FStar.ReflexiveTransitiveClosure.Closure
                                  a
                                  @x0
                                  @x1
                                  @x5
                                  @x6
                                  @x7
                                  @x8
                                  @x9))))))
                            :qid @query.7)))
                         :qid @query.6))))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))))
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
(echo "label_7")
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ReflexiveTransitiveClosure.__proj__Closure__item___3, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.ReflexiveTransitiveClosure.__proj__Closure__item__y
 (Universe Term Term Term Term Term)
 Term)
; Projector equation
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Closure__item__y; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,18-26,19); use=FStar.ReflexiveTransitiveClosure.fst(26,18-26,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.__proj__Closure__item__y @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.ReflexiveTransitiveClosure.Closure_@y @x5))
    :pattern ((FStar.ReflexiveTransitiveClosure.__proj__Closure__item__y @u0 @x1 @x2 @x3 @x4 @x5))
    :qid proj_equation_FStar.ReflexiveTransitiveClosure.Closure_@y))
  :named proj_equation_FStar.ReflexiveTransitiveClosure.Closure_@y))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.__proj__Closure__item__y; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(26,18-26,19); use=FStar.ReflexiveTransitiveClosure.fst(26,18-26,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 @u0 @x1 @x2 @x3 @x4)))
     (HasType
      (FStar.ReflexiveTransitiveClosure.__proj__Closure__item__y @u0 @x1 @x2 @x3 @x4 @x5)
      @x1))
    :pattern ((FStar.ReflexiveTransitiveClosure.__proj__Closure__item__y @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.ReflexiveTransitiveClosure.__proj__Closure__item__y))
  :named typing_FStar.ReflexiveTransitiveClosure.__proj__Closure__item__y))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.ReflexiveTransitiveClosure._closure r _ _ {Closure? _}).
;   (* - Could not prove post-condition *)
;   (~(Closure? projectee) ==> Prims.l_False) /\
;   (forall (b: a)
;       (b: a)
;       (b: a)
;       (b: FStar.ReflexiveTransitiveClosure._closure r b b)
;       (b: FStar.ReflexiveTransitiveClosure._closure r b b).
;       projectee == FStar.ReflexiveTransitiveClosure.Closure b b b b b ==>
;       b == _ /\ b == _ /\ Closure? (FStar.ReflexiveTransitiveClosure.Closure b b b b b) /\
;       (forall (return_val: _: FStar.ReflexiveTransitiveClosure._closure r _ _ {Closure? _}).
;           return_val == FStar.ReflexiveTransitiveClosure.Closure b b b b b ==>
;           (forall (any_result: a).
;               (FStar.ReflexiveTransitiveClosure.Closure b b b b b).y == any_result ==>
;               b == _ /\ b == _ /\ Closure? (FStar.ReflexiveTransitiveClosure.Closure b b b b b))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Closure__item___4’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 a @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
      (and
       (implies
        ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
        (not
         ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
         (BoxBool_proj_0 (FStar.ReflexiveTransitiveClosure.uu___is_Closure a @x0 @x1 @x2 @x3 @x4)))
        label_1)
       ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 @x0)
          ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 @x0)
             ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
             (forall ((@x7 Term))
              (! (implies
                (HasType @x7 @x0)
                ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType @x8 (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x5 @x6))
                   ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x6 @x7))
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                       (=
                        @x4
                        (FStar.ReflexiveTransitiveClosure.Closure a @x0 @x1 @x5 @x6 @x7 @x8 @x9)))
                      ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                      (and
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                       (or
                        label_2
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                        (= @x5 @x2))
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                       (or
                        label_3
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                        (= @x7 @x3))
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                       (or
                        label_4
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                        (BoxBool_proj_0
                         (FStar.ReflexiveTransitiveClosure.uu___is_Closure
                          a
                          @x0
                          @x1
                          @x2
                          @x3
                          (FStar.ReflexiveTransitiveClosure.Closure a @x0 @x1 @x5 @x6 @x7 @x8 @x9))))
                       ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                       (forall ((@x10 Term))
                        (! (implies
                          (and
                           (HasType
                            @x10
                            (Tm_refine_2e60a733a0f64fa46bb700f635d1aa75 a @x0 @x1 @x2 @x3))
                           ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                           (=
                            @x10
                            (FStar.ReflexiveTransitiveClosure.Closure a @x0 @x1 @x5 @x6 @x7 @x8 @x9)))
                          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                          (forall ((@x11 Term))
                           (! (implies
                             (and
                              (HasType @x11 @x0)
                              (=
                               (FStar.ReflexiveTransitiveClosure.__proj__Closure__item__y
                                a
                                @x0
                                @x1
                                @x2
                                @x3
                                (FStar.ReflexiveTransitiveClosure.Closure
                                 a
                                 @x0
                                 @x1
                                 @x5
                                 @x6
                                 @x7
                                 @x8
                                 @x9))
                               @x11))
                             ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                             (and
                              ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                              (or
                               label_5
                               ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                               (= @x5 @x2))
                              ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                              (or
                               label_6
                               ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                               (= @x7 @x3))
                              ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                              (or
                               label_7
                               ;; def=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9); use=FStar.ReflexiveTransitiveClosure.fst(26,2-26,9)
                               (BoxBool_proj_0
                                (FStar.ReflexiveTransitiveClosure.uu___is_Closure
                                 a
                                 @x0
                                 @x1
                                 @x2
                                 @x3
                                 (FStar.ReflexiveTransitiveClosure.Closure
                                  a
                                  @x0
                                  @x1
                                  @x5
                                  @x6
                                  @x7
                                  @x8
                                  @x9))))))
                            :qid @query.7)))
                         :qid @query.6))))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))))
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
(echo "label_7")
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ReflexiveTransitiveClosure.__proj__Closure__item___4, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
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
; haseq for Tm_refine_0c9cc7066f159da9f2304f36bc009670
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x3)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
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
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
      (Valid
       ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
       (ApplyTT (ApplyTT @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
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
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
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
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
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
(declare-fun uu___992 () Universe)
; a : Type (Type)
(declare-fun x_a9b8152591f28b850112f50903b7cee8_1 () Term)
; binder_x_a9b8152591f28b850112f50903b7cee8_1
;;; Fact-ids: 
(assert
 (! (HasType x_a9b8152591f28b850112f50903b7cee8_1 (Tm_type uu___992))
  :named binder_x_a9b8152591f28b850112f50903b7cee8_1))
; r : FStar.ReflexiveTransitiveClosure.binrel a (FStar.ReflexiveTransitiveClosure.binrel a)
(declare-fun x_6369b49b99cafe331ad78f4b5c0cdccc_2 () Term)
; binder_x_6369b49b99cafe331ad78f4b5c0cdccc_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_6369b49b99cafe331ad78f4b5c0cdccc_2
   (FStar.ReflexiveTransitiveClosure.binrel uu___992 x_a9b8152591f28b850112f50903b7cee8_1))
  :named binder_x_6369b49b99cafe331ad78f4b5c0cdccc_2))
; p : _: a -> _: a -> Prims.prop (_: a -> _: a -> Prims.prop)
(declare-fun x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 () Term)
; _: a -> _: a -> prop
(declare-fun Tm_arrow_2695f93def33f35c3a293bc1c76311b9 (Universe) Term)
; kinding_Tm_arrow_2695f93def33f35c3a293bc1c76311b9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-31,57); use=FStar.ReflexiveTransitiveClosure.fst(31,43-31,57)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_2695f93def33f35c3a293bc1c76311b9 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_2695f93def33f35c3a293bc1c76311b9 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_2695f93def33f35c3a293bc1c76311b9))
  :named kinding_Tm_arrow_2695f93def33f35c3a293bc1c76311b9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-31,57); use=FStar.ReflexiveTransitiveClosure.fst(31,43-31,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2695f93def33f35c3a293bc1c76311b9 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2695f93def33f35c3a293bc1c76311b9 @u2)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_2695f93def33f35c3a293bc1c76311b9))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_2695f93def33f35c3a293bc1c76311b9))
; interpretation_Tm_arrow_2695f93def33f35c3a293bc1c76311b9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-31,57); use=FStar.ReflexiveTransitiveClosure.fst(31,43-31,57)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2695f93def33f35c3a293bc1c76311b9 @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-31,57); use=FStar.ReflexiveTransitiveClosure.fst(31,43-31,57)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_a9b8152591f28b850112f50903b7cee8_1)
          (HasType @x3 x_a9b8152591f28b850112f50903b7cee8_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_2695f93def33f35c3a293bc1c76311b9.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-31,57); use=FStar.ReflexiveTransitiveClosure.fst(31,43-31,57)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_a9b8152591f28b850112f50903b7cee8_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_2695f93def33f35c3a293bc1c76311b9.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2695f93def33f35c3a293bc1c76311b9 @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_2695f93def33f35c3a293bc1c76311b9))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_2695f93def33f35c3a293bc1c76311b9))
; binder_x_a0c75f6b8dd0f2e99ed352aa897b9be9_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_a0c75f6b8dd0f2e99ed352aa897b9be9_3
   (Tm_arrow_2695f93def33f35c3a293bc1c76311b9 uu___992))
  :named binder_x_a0c75f6b8dd0f2e99ed352aa897b9be9_3))
; f_refl : x: a -> Prims.squash (p x x) (x: a -> Prims.squash (p x x))
(declare-fun x_c69f4d49d917b11f23a8db389e09c860_4 () Term)
; x: a -> squash (p x x)
(declare-fun Tm_arrow_664fbe1966463ba496613369bafdab12 (Universe) Term)
; kinding_Tm_arrow_664fbe1966463ba496613369bafdab12
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-32,46); use=FStar.ReflexiveTransitiveClosure.fst(32,27-32,46)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_664fbe1966463ba496613369bafdab12 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_664fbe1966463ba496613369bafdab12 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_664fbe1966463ba496613369bafdab12))
  :named kinding_Tm_arrow_664fbe1966463ba496613369bafdab12))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-32,46); use=FStar.ReflexiveTransitiveClosure.fst(32,27-32,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_664fbe1966463ba496613369bafdab12 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_664fbe1966463ba496613369bafdab12 @u2)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_664fbe1966463ba496613369bafdab12))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_664fbe1966463ba496613369bafdab12))
; interpretation_Tm_arrow_664fbe1966463ba496613369bafdab12
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-32,46); use=FStar.ReflexiveTransitiveClosure.fst(32,27-32,46)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_664fbe1966463ba496613369bafdab12 @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-32,46); use=FStar.ReflexiveTransitiveClosure.fst(32,27-32,46)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_a9b8152591f28b850112f50903b7cee8_1)
         (HasType
          (ApplyTT @x0 @x2)
          (Prims.squash (ApplyTT (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x2) @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_664fbe1966463ba496613369bafdab12.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_664fbe1966463ba496613369bafdab12 @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_664fbe1966463ba496613369bafdab12))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_664fbe1966463ba496613369bafdab12))
; binder_x_c69f4d49d917b11f23a8db389e09c860_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_c69f4d49d917b11f23a8db389e09c860_4
   (Tm_arrow_664fbe1966463ba496613369bafdab12 uu___992))
  :named binder_x_c69f4d49d917b11f23a8db389e09c860_4))
; f_step : x: a -> y: a{r x y} -> Prims.squash (p x y) (x: a -> y: a{r x y} -> Prims.squash (p x y))
(declare-fun x_58d46b5a90900f80e5beb938e60ad463_5 () Term)
(declare-fun Tm_refine_2589f278dc596b3aa2dc70d7b429db9c (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(33,32-33,45); use=FStar.ReflexiveTransitiveClosure.fst(33,32-33,45)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_2589f278dc596b3aa2dc70d7b429db9c @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_2589f278dc596b3aa2dc70d7b429db9c @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_2589f278dc596b3aa2dc70d7b429db9c))
  :named refinement_kinding_Tm_refine_2589f278dc596b3aa2dc70d7b429db9c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(33,32-33,45); use=FStar.ReflexiveTransitiveClosure.fst(33,32-33,45)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2589f278dc596b3aa2dc70d7b429db9c @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 x_a9b8152591f28b850112f50903b7cee8_1)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(33,38-33,43); use=FStar.ReflexiveTransitiveClosure.fst(33,38-33,43)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(33,38-33,43); use=FStar.ReflexiveTransitiveClosure.fst(33,38-33,43)
       (ApplyTT (ApplyTT x_6369b49b99cafe331ad78f4b5c0cdccc_2 @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2589f278dc596b3aa2dc70d7b429db9c @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_2589f278dc596b3aa2dc70d7b429db9c))
  :named refinement_interpretation_Tm_refine_2589f278dc596b3aa2dc70d7b429db9c))
; haseq for Tm_refine_2589f278dc596b3aa2dc70d7b429db9c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(33,32-33,45); use=FStar.ReflexiveTransitiveClosure.fst(33,32-33,45)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_2589f278dc596b3aa2dc70d7b429db9c @u0 @x1)))
     (Valid (Prims.hasEq @u0 x_a9b8152591f28b850112f50903b7cee8_1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_2589f278dc596b3aa2dc70d7b429db9c @u0 @x1))))
    :qid haseqTm_refine_2589f278dc596b3aa2dc70d7b429db9c))
  :named haseqTm_refine_2589f278dc596b3aa2dc70d7b429db9c))
; x: a -> y: a{r x y} -> squash (p x y)
(declare-fun Tm_arrow_65e780a0c7918018d15a586c83e6effd (Universe) Term)
; kinding_Tm_arrow_65e780a0c7918018d15a586c83e6effd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_65e780a0c7918018d15a586c83e6effd @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_65e780a0c7918018d15a586c83e6effd @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_65e780a0c7918018d15a586c83e6effd))
  :named kinding_Tm_arrow_65e780a0c7918018d15a586c83e6effd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_65e780a0c7918018d15a586c83e6effd @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_65e780a0c7918018d15a586c83e6effd @u2)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_65e780a0c7918018d15a586c83e6effd))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_65e780a0c7918018d15a586c83e6effd))
; interpretation_Tm_arrow_65e780a0c7918018d15a586c83e6effd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_65e780a0c7918018d15a586c83e6effd @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_a9b8152591f28b850112f50903b7cee8_1)
          (HasType @x3 (Tm_refine_2589f278dc596b3aa2dc70d7b429db9c @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Prims.squash (ApplyTT (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x2) @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_65e780a0c7918018d15a586c83e6effd.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_a9b8152591f28b850112f50903b7cee8_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_65e780a0c7918018d15a586c83e6effd.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_65e780a0c7918018d15a586c83e6effd @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_65e780a0c7918018d15a586c83e6effd))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_65e780a0c7918018d15a586c83e6effd))
; binder_x_58d46b5a90900f80e5beb938e60ad463_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_58d46b5a90900f80e5beb938e60ad463_5
   (Tm_arrow_65e780a0c7918018d15a586c83e6effd uu___992))
  :named binder_x_58d46b5a90900f80e5beb938e60ad463_5))
; f_closure : x: a -> y: a -> z: a{p x y /\ p y z} -> Prims.squash (p x z) (x: a -> y: a -> z: a{p x y /\ p y z} -> Prims.squash (p x z))
(declare-fun x_360a9c05e01c0664c1c04dbcfb2230a1_6 () Term)
(declare-fun Tm_refine_dbd867cb0fa73036402b29f777cadb0c (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64); use=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_dbd867cb0fa73036402b29f777cadb0c @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_dbd867cb0fa73036402b29f777cadb0c @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_dbd867cb0fa73036402b29f777cadb0c))
  :named refinement_kinding_Tm_refine_dbd867cb0fa73036402b29f777cadb0c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64); use=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dbd867cb0fa73036402b29f777cadb0c @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 x_a9b8152591f28b850112f50903b7cee8_1)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53); use=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53); use=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53)
       (ApplyTT (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x3) @x4))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62); use=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62); use=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62)
       (ApplyTT (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dbd867cb0fa73036402b29f777cadb0c @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_dbd867cb0fa73036402b29f777cadb0c))
  :named refinement_interpretation_Tm_refine_dbd867cb0fa73036402b29f777cadb0c))
; haseq for Tm_refine_dbd867cb0fa73036402b29f777cadb0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64); use=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_dbd867cb0fa73036402b29f777cadb0c @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 x_a9b8152591f28b850112f50903b7cee8_1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_dbd867cb0fa73036402b29f777cadb0c @u0 @x1 @x2))))
    :qid haseqTm_refine_dbd867cb0fa73036402b29f777cadb0c))
  :named haseqTm_refine_dbd867cb0fa73036402b29f777cadb0c))
; x: a -> y: a -> z: a{p x y /\ p y z} -> squash (p x z)
(declare-fun Tm_arrow_0bc8730c1d960277a545e781f92d62b1 (Universe) Term)
; kinding_Tm_arrow_0bc8730c1d960277a545e781f92d62b1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_0bc8730c1d960277a545e781f92d62b1 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_0bc8730c1d960277a545e781f92d62b1 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_0bc8730c1d960277a545e781f92d62b1))
  :named kinding_Tm_arrow_0bc8730c1d960277a545e781f92d62b1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_0bc8730c1d960277a545e781f92d62b1 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_0bc8730c1d960277a545e781f92d62b1 @u2)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_0bc8730c1d960277a545e781f92d62b1))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_0bc8730c1d960277a545e781f92d62b1))
; interpretation_Tm_arrow_0bc8730c1d960277a545e781f92d62b1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0bc8730c1d960277a545e781f92d62b1 @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 x_a9b8152591f28b850112f50903b7cee8_1)
          (HasType @x3 x_a9b8152591f28b850112f50903b7cee8_1)
          (HasType @x4 (Tm_refine_dbd867cb0fa73036402b29f777cadb0c @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Prims.squash (ApplyTT (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x2) @x4))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_0bc8730c1d960277a545e781f92d62b1.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_a9b8152591f28b850112f50903b7cee8_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_0bc8730c1d960277a545e781f92d62b1.2))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_a9b8152591f28b850112f50903b7cee8_1)
          (HasType @x3 x_a9b8152591f28b850112f50903b7cee8_1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_0bc8730c1d960277a545e781f92d62b1.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0bc8730c1d960277a545e781f92d62b1 @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_0bc8730c1d960277a545e781f92d62b1))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_0bc8730c1d960277a545e781f92d62b1))
; binder_x_360a9c05e01c0664c1c04dbcfb2230a1_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_360a9c05e01c0664c1c04dbcfb2230a1_6
   (Tm_arrow_0bc8730c1d960277a545e781f92d62b1 uu___992))
  :named binder_x_360a9c05e01c0664c1c04dbcfb2230a1_6))
; x : a (a)
(declare-fun x_2fec589d04ceadca827efc7f3bfefc54_7 () Term)
; binder_x_2fec589d04ceadca827efc7f3bfefc54_7
;;; Fact-ids: 
(assert
 (! (HasType x_2fec589d04ceadca827efc7f3bfefc54_7 x_a9b8152591f28b850112f50903b7cee8_1)
  :named binder_x_2fec589d04ceadca827efc7f3bfefc54_7))
; y : a (a)
(declare-fun x_2fec589d04ceadca827efc7f3bfefc54_8 () Term)
; binder_x_2fec589d04ceadca827efc7f3bfefc54_8
;;; Fact-ids: 
(assert
 (! (HasType x_2fec589d04ceadca827efc7f3bfefc54_8 x_a9b8152591f28b850112f50903b7cee8_1)
  :named binder_x_2fec589d04ceadca827efc7f3bfefc54_8))
; xy : FStar.ReflexiveTransitiveClosure._closure r x y (FStar.ReflexiveTransitiveClosure._closure r x y)
(declare-fun x_63895f16127ae91c21ee1c37105e2a44_9 () Term)
; binder_x_63895f16127ae91c21ee1c37105e2a44_9
;;; Fact-ids: 
(assert
 (! (HasType
   x_63895f16127ae91c21ee1c37105e2a44_9
   (FStar.ReflexiveTransitiveClosure._closure
    uu___992
    x_a9b8152591f28b850112f50903b7cee8_1
    x_6369b49b99cafe331ad78f4b5c0cdccc_2
    x_2fec589d04ceadca827efc7f3bfefc54_7
    x_2fec589d04ceadca827efc7f3bfefc54_8))
  :named binder_x_63895f16127ae91c21ee1c37105e2a44_9))

; x: a -> squash (p x x)
(declare-fun Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 (Term Term Universe) Term)
; kinding_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-32,46); use=FStar.ReflexiveTransitiveClosure.fst(32,27-32,46)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1))
  :named kinding_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-32,46); use=FStar.ReflexiveTransitiveClosure.fst(32,27-32,46)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x2 @x3 @u4)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1))
; interpretation_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-32,46); use=FStar.ReflexiveTransitiveClosure.fst(32,27-32,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x1 @x2 @u3))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-32,46); use=FStar.ReflexiveTransitiveClosure.fst(32,27-32,46)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Prims.squash (ApplyTT (ApplyTT @x2 @x4) @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x1 @x2 @u3)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1))

; x: a -> y: a{r x y} -> squash (p x y)
(declare-fun Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 (Term Universe Term Term) Term)
; kinding_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640))
  :named kinding_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x2 @u3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x2 @u3 @x4 @x5)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640))
; interpretation_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x5 @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) (Prims.squash (ApplyTT (ApplyTT @x4 @x5) @x6))))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x1 @u2 @x3 @x4)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640))
(declare-fun Tm_refine_c89e03f73991239f906d5afd0114d1d1 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64); use=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c89e03f73991239f906d5afd0114d1d1))
  :named refinement_kinding_Tm_refine_c89e03f73991239f906d5afd0114d1d1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64); use=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x6)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53); use=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53); use=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53)
       (ApplyTT (ApplyTT @x3 @x4) @x5))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62); use=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62); use=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62)
       (ApplyTT (ApplyTT @x3 @x5) @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_c89e03f73991239f906d5afd0114d1d1))
  :named refinement_interpretation_Tm_refine_c89e03f73991239f906d5afd0114d1d1))
; haseq for Tm_refine_c89e03f73991239f906d5afd0114d1d1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64); use=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x4)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_c89e03f73991239f906d5afd0114d1d1))
  :named haseqTm_refine_c89e03f73991239f906d5afd0114d1d1))
; x: a -> y: a -> z: a{p x y /\ p y z} -> squash (p x z)
(declare-fun Tm_arrow_8e1cd92b953c92abbbd0364cb979915d (Term Universe Term) Term)
; kinding_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d))
  :named kinding_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x2 @u3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x2 @u3 @x4)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d))
; interpretation_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x1 @u2 @x3))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u2 @x3 @x4 @x5 @x1)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Prims.squash (ApplyTT (ApplyTT @x3 @x4) @x6))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d.2))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x1 @u2 @x3)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d))
(declare-fun Tm_refine_297c297ee203b29873666f432e56a4e3 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-43,19); use=FStar.ReflexiveTransitiveClosure.fst(35,28-43,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_297c297ee203b29873666f432e56a4e3 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_297c297ee203b29873666f432e56a4e3 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_297c297ee203b29873666f432e56a4e3))
  :named refinement_kinding_Tm_refine_297c297ee203b29873666f432e56a4e3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-43,19); use=FStar.ReflexiveTransitiveClosure.fst(35,28-43,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_297c297ee203b29873666f432e56a4e3 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ReflexiveTransitiveClosure._closure @u2 @x3 @x4 @x5 @x6))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
       (Prims.precedes
        @u2
        @u2
        (FStar.ReflexiveTransitiveClosure._closure @u2 @x3 @x4 @x5 @x6)
        (FStar.ReflexiveTransitiveClosure._closure
         @u2
         x_a9b8152591f28b850112f50903b7cee8_1
         x_6369b49b99cafe331ad78f4b5c0cdccc_2
         x_2fec589d04ceadca827efc7f3bfefc54_7
         x_2fec589d04ceadca827efc7f3bfefc54_8)
        @x1
        x_63895f16127ae91c21ee1c37105e2a44_9))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_297c297ee203b29873666f432e56a4e3 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_297c297ee203b29873666f432e56a4e3))
  :named refinement_interpretation_Tm_refine_297c297ee203b29873666f432e56a4e3))
; haseq for Tm_refine_297c297ee203b29873666f432e56a4e3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-43,19); use=FStar.ReflexiveTransitiveClosure.fst(35,28-43,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_297c297ee203b29873666f432e56a4e3 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_297c297ee203b29873666f432e56a4e3 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_297c297ee203b29873666f432e56a4e3))
  :named haseqTm_refine_297c297ee203b29873666f432e56a4e3))
(declare-fun
 FStar.ReflexiveTransitiveClosure.induct_
 (Universe Term Term Term Term Term Term Term Term Term)
 Term)







; r: binrel a ->     p: (_: a -> _: a -> prop) ->     f_refl: (x: a -> squash (p x x)) ->     f_step: (x: a -> y: a{r x y} -> squash (p x y)) ->     f_closure: (x: a -> y: a -> z: a{p x y /\ p y z} -> squash (p x z)) ->     x: a ->     y: a ->     xy: _closure r x y {xy << xy}   -> Tot (squash (p x y))
(declare-fun Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7 (Universe) Term)
; kinding_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-43,19); use=FStar.ReflexiveTransitiveClosure.fst(31,20-43,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7))
  :named kinding_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-43,19); use=FStar.ReflexiveTransitiveClosure.fst(31,20-43,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7 @u2)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7))
; interpretation_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-43,19); use=FStar.ReflexiveTransitiveClosure.fst(31,20-43,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7 @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-43,19); use=FStar.ReflexiveTransitiveClosure.fst(31,20-43,19)
      (forall
        ((@x2 Term)
         (@x3 Term)
         (@x4 Term)
         (@x5 Term)
         (@x6 Term)
         (@x7 Term)
         (@x8 Term)
         (@x9 Term)
         (@x10 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1))
          (HasType @x5 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x2 @x4 @u1))
          (HasType @x6 (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x2 @u1 @x3 @x4))
          (HasType @x7 (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x2 @u1 @x4))
          (HasType @x8 @x2)
          (HasType @x9 @x2)
          (HasType @x10 (Tm_refine_297c297ee203b29873666f432e56a4e3 @u1 @x2 @x3 @x8 @x9)))
         (HasType
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
             @x8)
            @x9)
           @x10)
          (Prims.squash (ApplyTT (ApplyTT @x4 @x8) @x9))))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
             @x8)
            @x9)
           @x10))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-43,19); use=FStar.ReflexiveTransitiveClosure.fst(31,20-43,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7.2))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-43,19); use=FStar.ReflexiveTransitiveClosure.fst(31,20-43,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7.3))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-43,19); use=FStar.ReflexiveTransitiveClosure.fst(31,20-43,19)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7.4))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-43,19); use=FStar.ReflexiveTransitiveClosure.fst(31,20-43,19)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1))
          (HasType @x5 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x2 @x4 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7.5))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-43,19); use=FStar.ReflexiveTransitiveClosure.fst(31,20-43,19)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1))
          (HasType @x5 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x2 @x4 @u1))
          (HasType @x6 (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x2 @u1 @x3 @x4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7.6))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-43,19); use=FStar.ReflexiveTransitiveClosure.fst(31,20-43,19)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1))
          (HasType @x5 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x2 @x4 @u1))
          (HasType @x6 (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x2 @u1 @x3 @x4))
          (HasType @x7 (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x2 @u1 @x4)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7.7))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-43,19); use=FStar.ReflexiveTransitiveClosure.fst(31,20-43,19)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1))
          (HasType @x5 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x2 @x4 @u1))
          (HasType @x6 (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x2 @u1 @x3 @x4))
          (HasType @x7 (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x2 @u1 @x4))
          (HasType @x8 @x2))
         (IsTotFun
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
           @x8)))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
           @x8))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7.8))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-43,19); use=FStar.ReflexiveTransitiveClosure.fst(31,20-43,19)
      (forall
        ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1))
          (HasType @x5 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x2 @x4 @u1))
          (HasType @x6 (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x2 @u1 @x3 @x4))
          (HasType @x7 (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x2 @u1 @x4))
          (HasType @x8 @x2)
          (HasType @x9 @x2))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
            @x8)
           @x9)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
            @x8)
           @x9))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7.9))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7 @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7))
(declare-fun FStar.ReflexiveTransitiveClosure.induct_@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,8-31,15); use=FStar.ReflexiveTransitiveClosure.fst(31,8-31,15)
  (forall ((@u0 Universe))
   (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,8-31,15); use=FStar.ReflexiveTransitiveClosure.fst(31,8-31,15)
    (forall
      ((@x1 Term)
       (@x2 Term)
       (@x3 Term)
       (@x4 Term)
       (@x5 Term)
       (@x6 Term)
       (@x7 Term)
       (@x8 Term)
       (@x9 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.induct_@tok @u0) @x1) @x2)
              @x3)
             @x4)
            @x5)
           @x6)
          @x7)
         @x8)
        @x9)
       (FStar.ReflexiveTransitiveClosure.induct_ @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.induct_@tok @u0) @x1) @x2)
               @x3)
              @x4)
             @x5)
            @x6)
           @x7)
          @x8)
         @x9))
      :pattern ((FStar.ReflexiveTransitiveClosure.induct_ @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
      :qid token_correspondence_FStar.ReflexiveTransitiveClosure.induct_.1))
    :pattern ((FStar.ReflexiveTransitiveClosure.induct_@tok @u0))
    :qid token_correspondence_FStar.ReflexiveTransitiveClosure.induct_))
  :named token_correspondence_FStar.ReflexiveTransitiveClosure.induct_))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,8-31,15); use=FStar.ReflexiveTransitiveClosure.fst(31,8-31,15)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.ReflexiveTransitiveClosure.induct_@tok @u0)
     (Tm_arrow_87247d3d6cc1707c7c764e0645f9daf7 @u0))
    :pattern ((FStar.ReflexiveTransitiveClosure.induct_@tok @u0))
    :qid function_token_typing_FStar.ReflexiveTransitiveClosure.induct_))
  :named function_token_typing_FStar.ReflexiveTransitiveClosure.induct_))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,8-31,15); use=FStar.ReflexiveTransitiveClosure.fst(31,8-31,15)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
      (HasType @x4 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x1 @x3 @u0))
      (HasType @x5 (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x1 @u0 @x2 @x3))
      (HasType @x6 (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x1 @u0 @x3))
      (HasType @x7 @x1)
      (HasType @x8 @x1)
      (HasType @x9 (Tm_refine_297c297ee203b29873666f432e56a4e3 @u0 @x1 @x2 @x7 @x8)))
     (HasType
      (FStar.ReflexiveTransitiveClosure.induct_ @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (Prims.squash (ApplyTT (ApplyTT @x3 @x7) @x8))))
    :pattern ((FStar.ReflexiveTransitiveClosure.induct_ @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid typing_FStar.ReflexiveTransitiveClosure.induct_))
  :named typing_FStar.ReflexiveTransitiveClosure.induct_))
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.squash (p x y))).
;   (forall (x: Prims.squash (p x y)). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Refl? xy) /\ ~(Step? xy) /\ ~(Closure? xy) ==> Prims.l_False) /\
;   (forall (b: a).
;       xy == FStar.ReflexiveTransitiveClosure.Refl b ==>
;       (forall (b: Prims.squash (p b b)). p b b ==> p x y)) /\
;   (~(Refl? xy) ==>
;     (forall (b: a) (b: a) (b: Prims.squash (r b b)).
;         xy == FStar.ReflexiveTransitiveClosure.Step b b b ==>
;         r b b /\
;         (forall (any_result: a).
;             b == any_result ==> (forall (any_result: Prims.squash (p b b)). p b b ==> p x y))) /\
;     (~(Step? xy) ==>
;       (forall (b: a)
;           (b: a)
;           (b: a)
;           (b: FStar.ReflexiveTransitiveClosure._closure r b b)
;           (b: FStar.ReflexiveTransitiveClosure._closure r b b).
;           xy == FStar.ReflexiveTransitiveClosure.Closure b b b b b ==>
;           b << xy /\
;           (forall (any_result: FStar.ReflexiveTransitiveClosure._closure r b b).
;               b == any_result ==>
;               (forall (any_result: Prims.squash (p b b)).
;                   b << xy /\
;                   (forall (any_result: FStar.ReflexiveTransitiveClosure._closure r b b).
;                       b == any_result ==>
;                       (forall (any_result: Prims.squash (p b b)).
;                           p b b /\ p b b /\
;                           (forall (any_result: a).
;                               b == any_result ==>
;                               (forall (any_result: Prims.squash (p b b)). p b b ==> p x y)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec induct_’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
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
        (Prims.pure_post
         U_zero
         (Prims.squash
          (ApplyTT
           (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 x_2fec589d04ceadca827efc7f3bfefc54_7)
           x_2fec589d04ceadca827efc7f3bfefc54_8))))
       ;; def=Prims.fst(368,29-368,90); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
      (and
       (implies
        ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-35,30); use=FStar.ReflexiveTransitiveClosure.fst(37,8-37,10)
        (and
         ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-35,30); use=FStar.ReflexiveTransitiveClosure.fst(37,8-37,10)
         (not
          ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-35,30); use=FStar.ReflexiveTransitiveClosure.fst(37,8-37,10)
          (BoxBool_proj_0
           (FStar.ReflexiveTransitiveClosure.uu___is_Refl
            uu___992
            x_a9b8152591f28b850112f50903b7cee8_1
            x_6369b49b99cafe331ad78f4b5c0cdccc_2
            x_2fec589d04ceadca827efc7f3bfefc54_7
            x_2fec589d04ceadca827efc7f3bfefc54_8
            x_63895f16127ae91c21ee1c37105e2a44_9)))
         ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-35,30); use=FStar.ReflexiveTransitiveClosure.fst(37,8-37,10)
         (not
          ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-35,30); use=FStar.ReflexiveTransitiveClosure.fst(37,8-37,10)
          (BoxBool_proj_0
           (FStar.ReflexiveTransitiveClosure.uu___is_Step
            uu___992
            x_a9b8152591f28b850112f50903b7cee8_1
            x_6369b49b99cafe331ad78f4b5c0cdccc_2
            x_2fec589d04ceadca827efc7f3bfefc54_7
            x_2fec589d04ceadca827efc7f3bfefc54_8
            x_63895f16127ae91c21ee1c37105e2a44_9)))
         ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-35,30); use=FStar.ReflexiveTransitiveClosure.fst(37,8-37,10)
         (not
          ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-35,30); use=FStar.ReflexiveTransitiveClosure.fst(37,8-37,10)
          (BoxBool_proj_0
           (FStar.ReflexiveTransitiveClosure.uu___is_Closure
            uu___992
            x_a9b8152591f28b850112f50903b7cee8_1
            x_6369b49b99cafe331ad78f4b5c0cdccc_2
            x_2fec589d04ceadca827efc7f3bfefc54_7
            x_2fec589d04ceadca827efc7f3bfefc54_8
            x_63895f16127ae91c21ee1c37105e2a44_9))))
        label_1)
       ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 x_a9b8152591f28b850112f50903b7cee8_1)
           ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-38,10); use=FStar.ReflexiveTransitiveClosure.fst(37,8-38,10)
           (=
            x_63895f16127ae91c21ee1c37105e2a44_9
            (FStar.ReflexiveTransitiveClosure.Refl
             uu___992
             x_a9b8152591f28b850112f50903b7cee8_1
             x_6369b49b99cafe331ad78f4b5c0cdccc_2
             @x1)))
          ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType
               @x2
               (Prims.squash (ApplyTT (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x1) @x1)))
              ;; def=FStar.ReflexiveTransitiveClosure.fst(32,39-32,46); use=FStar.ReflexiveTransitiveClosure.fst(38,14-38,20)
              (Valid
               ;; def=FStar.ReflexiveTransitiveClosure.fst(32,39-32,46); use=FStar.ReflexiveTransitiveClosure.fst(38,14-38,20)
               (ApplyTT (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x1) @x1)))
             ;; def=FStar.ReflexiveTransitiveClosure.fst(36,14-36,21); use=FStar.ReflexiveTransitiveClosure.fst(38,14-38,22)
             (or
              label_2
              ;; def=FStar.ReflexiveTransitiveClosure.fst(36,14-36,21); use=FStar.ReflexiveTransitiveClosure.fst(38,14-38,22)
              (Valid
               ;; def=FStar.ReflexiveTransitiveClosure.fst(36,14-36,21); use=FStar.ReflexiveTransitiveClosure.fst(38,14-38,22)
               (ApplyTT
                (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 x_2fec589d04ceadca827efc7f3bfefc54_7)
                x_2fec589d04ceadca827efc7f3bfefc54_8))))
            :qid @query.3)))
         :qid @query.2))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
        (not
         ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-35,30); use=FStar.ReflexiveTransitiveClosure.fst(37,8-37,10)
         (BoxBool_proj_0
          (FStar.ReflexiveTransitiveClosure.uu___is_Refl
           uu___992
           x_a9b8152591f28b850112f50903b7cee8_1
           x_6369b49b99cafe331ad78f4b5c0cdccc_2
           x_2fec589d04ceadca827efc7f3bfefc54_7
           x_2fec589d04ceadca827efc7f3bfefc54_8
           x_63895f16127ae91c21ee1c37105e2a44_9)))
        ;; def=Prims.fst(355,2-355,39); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
        (and
         ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
         (forall ((@x1 Term))
          (! (implies
            (HasType @x1 x_a9b8152591f28b850112f50903b7cee8_1)
            ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_a9b8152591f28b850112f50903b7cee8_1)
               ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (Prims.squash (ApplyTT (ApplyTT x_6369b49b99cafe331ad78f4b5c0cdccc_2 @x1) @x2)))
                   ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-39,14); use=FStar.ReflexiveTransitiveClosure.fst(37,8-39,14)
                   (=
                    x_63895f16127ae91c21ee1c37105e2a44_9
                    (FStar.ReflexiveTransitiveClosure.Step
                     uu___992
                     x_a9b8152591f28b850112f50903b7cee8_1
                     x_6369b49b99cafe331ad78f4b5c0cdccc_2
                     @x1
                     @x2
                     @x3)))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                  (and
                   ;; def=FStar.ReflexiveTransitiveClosure.fst(33,38-33,43); use=FStar.ReflexiveTransitiveClosure.fst(39,27-39,28)
                   (or
                    label_3
                    ;; def=FStar.ReflexiveTransitiveClosure.fst(33,38-33,43); use=FStar.ReflexiveTransitiveClosure.fst(39,27-39,28)
                    (Valid
                     ;; def=FStar.ReflexiveTransitiveClosure.fst(33,38-33,43); use=FStar.ReflexiveTransitiveClosure.fst(39,27-39,28)
                     (ApplyTT (ApplyTT x_6369b49b99cafe331ad78f4b5c0cdccc_2 @x1) @x2)))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 x_a9b8152591f28b850112f50903b7cee8_1)
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(33,32-39,12); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                       (= @x2 @x4))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType
                           @x5
                           (Prims.squash
                            (ApplyTT (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x1) @x2)))
                          ;; def=FStar.ReflexiveTransitiveClosure.fst(33,56-33,63); use=FStar.ReflexiveTransitiveClosure.fst(39,18-39,24)
                          (Valid
                           ;; def=FStar.ReflexiveTransitiveClosure.fst(33,56-33,63); use=FStar.ReflexiveTransitiveClosure.fst(39,18-39,24)
                           (ApplyTT (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x1) @x2)))
                         ;; def=FStar.ReflexiveTransitiveClosure.fst(36,14-36,21); use=FStar.ReflexiveTransitiveClosure.fst(39,18-39,28)
                         (or
                          label_4
                          ;; def=FStar.ReflexiveTransitiveClosure.fst(36,14-36,21); use=FStar.ReflexiveTransitiveClosure.fst(39,18-39,28)
                          (Valid
                           ;; def=FStar.ReflexiveTransitiveClosure.fst(36,14-36,21); use=FStar.ReflexiveTransitiveClosure.fst(39,18-39,28)
                           (ApplyTT
                            (ApplyTT
                             x_a0c75f6b8dd0f2e99ed352aa897b9be9_3
                             x_2fec589d04ceadca827efc7f3bfefc54_7)
                            x_2fec589d04ceadca827efc7f3bfefc54_8))))
                        :qid @query.8)))
                     :qid @query.7))))
                 :qid @query.6)))
              :qid @query.5)))
           :qid @query.4))
         (implies
          ;; def=Prims.fst(355,19-355,21); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
          (not
           ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-35,30); use=FStar.ReflexiveTransitiveClosure.fst(37,8-37,10)
           (BoxBool_proj_0
            (FStar.ReflexiveTransitiveClosure.uu___is_Step
             uu___992
             x_a9b8152591f28b850112f50903b7cee8_1
             x_6369b49b99cafe331ad78f4b5c0cdccc_2
             x_2fec589d04ceadca827efc7f3bfefc54_7
             x_2fec589d04ceadca827efc7f3bfefc54_8
             x_63895f16127ae91c21ee1c37105e2a44_9)))
          ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
          (forall ((@x1 Term))
           (! (implies
             (HasType @x1 x_a9b8152591f28b850112f50903b7cee8_1)
             ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
             (forall ((@x2 Term))
              (! (implies
                (HasType @x2 x_a9b8152591f28b850112f50903b7cee8_1)
                ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 x_a9b8152591f28b850112f50903b7cee8_1)
                   ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType
                       @x4
                       (FStar.ReflexiveTransitiveClosure._closure
                        uu___992
                        x_a9b8152591f28b850112f50903b7cee8_1
                        x_6369b49b99cafe331ad78f4b5c0cdccc_2
                        @x1
                        @x2))
                      ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType
                           @x5
                           (FStar.ReflexiveTransitiveClosure._closure
                            uu___992
                            x_a9b8152591f28b850112f50903b7cee8_1
                            x_6369b49b99cafe331ad78f4b5c0cdccc_2
                            @x2
                            @x3))
                          ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-40,23); use=FStar.ReflexiveTransitiveClosure.fst(37,8-40,23)
                          (=
                           x_63895f16127ae91c21ee1c37105e2a44_9
                           (FStar.ReflexiveTransitiveClosure.Closure
                            uu___992
                            x_a9b8152591f28b850112f50903b7cee8_1
                            x_6369b49b99cafe331ad78f4b5c0cdccc_2
                            @x1
                            @x2
                            @x3
                            @x4
                            @x5)))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                         (and
                          ;; def=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19); use=FStar.ReflexiveTransitiveClosure.fst(41,53-41,55)
                          (or
                           label_5
                           ;; def=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19); use=FStar.ReflexiveTransitiveClosure.fst(41,53-41,55)
                           (Valid
                            ;; def=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19); use=FStar.ReflexiveTransitiveClosure.fst(41,53-41,55)
                            (Prims.precedes
                             uu___992
                             uu___992
                             (FStar.ReflexiveTransitiveClosure._closure
                              uu___992
                              x_a9b8152591f28b850112f50903b7cee8_1
                              x_6369b49b99cafe331ad78f4b5c0cdccc_2
                              @x1
                              @x2)
                             (FStar.ReflexiveTransitiveClosure._closure
                              uu___992
                              x_a9b8152591f28b850112f50903b7cee8_1
                              x_6369b49b99cafe331ad78f4b5c0cdccc_2
                              x_2fec589d04ceadca827efc7f3bfefc54_7
                              x_2fec589d04ceadca827efc7f3bfefc54_8)
                             @x4
                             x_63895f16127ae91c21ee1c37105e2a44_9)))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType
                               @x6
                               (FStar.ReflexiveTransitiveClosure._closure
                                uu___992
                                x_a9b8152591f28b850112f50903b7cee8_1
                                x_6369b49b99cafe331ad78f4b5c0cdccc_2
                                @x1
                                @x2))
                              ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-40,20); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                              (= @x4 @x6))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                             (forall ((@x7 Term))
                              (! (implies
                                (HasType
                                 @x7
                                 (Prims.squash
                                  (ApplyTT (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x1) @x2)))
                                ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                                (and
                                 ;; def=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19); use=FStar.ReflexiveTransitiveClosure.fst(42,53-42,55)
                                 (or
                                  label_6
                                  ;; def=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19); use=FStar.ReflexiveTransitiveClosure.fst(42,53-42,55)
                                  (Valid
                                   ;; def=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19); use=FStar.ReflexiveTransitiveClosure.fst(42,53-42,55)
                                   (Prims.precedes
                                    uu___992
                                    uu___992
                                    (FStar.ReflexiveTransitiveClosure._closure
                                     uu___992
                                     x_a9b8152591f28b850112f50903b7cee8_1
                                     x_6369b49b99cafe331ad78f4b5c0cdccc_2
                                     @x2
                                     @x3)
                                    (FStar.ReflexiveTransitiveClosure._closure
                                     uu___992
                                     x_a9b8152591f28b850112f50903b7cee8_1
                                     x_6369b49b99cafe331ad78f4b5c0cdccc_2
                                     x_2fec589d04ceadca827efc7f3bfefc54_7
                                     x_2fec589d04ceadca827efc7f3bfefc54_8)
                                    @x5
                                    x_63895f16127ae91c21ee1c37105e2a44_9)))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x8
                                      (FStar.ReflexiveTransitiveClosure._closure
                                       uu___992
                                       x_a9b8152591f28b850112f50903b7cee8_1
                                       x_6369b49b99cafe331ad78f4b5c0cdccc_2
                                       @x2
                                       @x3))
                                     ;; def=FStar.ReflexiveTransitiveClosure.fst(35,28-40,23); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                                     (= @x5 @x8))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (HasType
                                        @x9
                                        (Prims.squash
                                         (ApplyTT
                                          (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x2)
                                          @x3)))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                                       (and
                                        ;; def=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53); use=FStar.ReflexiveTransitiveClosure.fst(43,18-43,19)
                                        (or
                                         label_7
                                         ;; def=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53); use=FStar.ReflexiveTransitiveClosure.fst(43,18-43,19)
                                         (Valid
                                          ;; def=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53); use=FStar.ReflexiveTransitiveClosure.fst(43,18-43,19)
                                          (ApplyTT
                                           (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x1)
                                           @x2)))
                                        ;; def=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62); use=FStar.ReflexiveTransitiveClosure.fst(43,18-43,19)
                                        (or
                                         label_8
                                         ;; def=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62); use=FStar.ReflexiveTransitiveClosure.fst(43,18-43,19)
                                         (Valid
                                          ;; def=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62); use=FStar.ReflexiveTransitiveClosure.fst(43,18-43,19)
                                          (ApplyTT
                                           (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x2)
                                           @x3)))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                                        (forall ((@x10 Term))
                                         (! (implies
                                           (and
                                            (HasType @x10 x_a9b8152591f28b850112f50903b7cee8_1)
                                            ;; def=FStar.ReflexiveTransitiveClosure.fst(34,42-40,17); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                                            (= @x3 @x10))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(37,2-43,19)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x11
                                                (Prims.squash
                                                 (ApplyTT
                                                  (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x1)
                                                  @x3)))
                                               ;; def=FStar.ReflexiveTransitiveClosure.fst(34,75-34,82); use=FStar.ReflexiveTransitiveClosure.fst(43,4-43,13)
                                               (Valid
                                                ;; def=FStar.ReflexiveTransitiveClosure.fst(34,75-34,82); use=FStar.ReflexiveTransitiveClosure.fst(43,4-43,13)
                                                (ApplyTT
                                                 (ApplyTT x_a0c75f6b8dd0f2e99ed352aa897b9be9_3 @x1)
                                                 @x3)))
                                              ;; def=FStar.ReflexiveTransitiveClosure.fst(36,14-36,21); use=FStar.ReflexiveTransitiveClosure.fst(43,4-43,19)
                                              (or
                                               label_9
                                               ;; def=FStar.ReflexiveTransitiveClosure.fst(36,14-36,21); use=FStar.ReflexiveTransitiveClosure.fst(43,4-43,19)
                                               (Valid
                                                ;; def=FStar.ReflexiveTransitiveClosure.fst(36,14-36,21); use=FStar.ReflexiveTransitiveClosure.fst(43,4-43,19)
                                                (ApplyTT
                                                 (ApplyTT
                                                  x_a0c75f6b8dd0f2e99ed352aa897b9be9_3
                                                  x_2fec589d04ceadca827efc7f3bfefc54_7)
                                                 x_2fec589d04ceadca827efc7f3bfefc54_8))))
                                             :qid @query.19)))
                                          :qid @query.18))))
                                      :qid @query.17)))
                                   :qid @query.16))))
                               :qid @query.15)))
                            :qid @query.14))))
                        :qid @query.13)))
                     :qid @query.12)))
                  :qid @query.11)))
               :qid @query.10)))
            :qid @query.9)))))))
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
(echo "label_9")
(echo "label_8")
(echo "label_7")
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ReflexiveTransitiveClosure.induct_, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Nonempty.nonempty (Universe Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure._closure0 (Universe Term Term Term Term) Term)
; Equation for FStar.ReflexiveTransitiveClosure._closure0
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure0; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(28,4-28,13); use=FStar.ReflexiveTransitiveClosure.fst(28,4-28,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4)
     (FStar.Nonempty.nonempty @u0 (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.ReflexiveTransitiveClosure._closure0))
  :named equation_FStar.ReflexiveTransitiveClosure._closure0))
; free var typing
;;; Fact-ids: Name FStar.Nonempty.nonempty; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(18,4-18,12); use=FStar.Nonempty.fsti(18,4-18,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Nonempty.nonempty @u0 @x1) Prims.prop))
    :pattern ((FStar.Nonempty.nonempty @u0 @x1))
    :qid typing_FStar.Nonempty.nonempty))
  :named typing_FStar.Nonempty.nonempty))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure0; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(28,4-28,13); use=FStar.ReflexiveTransitiveClosure.fst(28,4-28,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.ReflexiveTransitiveClosure._closure0))
  :named typing_FStar.ReflexiveTransitiveClosure._closure0))
(push) ;; push{1
; universe local constant
(declare-fun uu___83 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0edbe6ced45e7f2659386962aa76763a (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(45,44-45,66); use=FStar.ReflexiveTransitiveClosure.fst(45,44-45,66)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0edbe6ced45e7f2659386962aa76763a @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0edbe6ced45e7f2659386962aa76763a @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0edbe6ced45e7f2659386962aa76763a))
  :named refinement_kinding_Tm_refine_0edbe6ced45e7f2659386962aa76763a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(45,44-45,66); use=FStar.ReflexiveTransitiveClosure.fst(45,44-45,66)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0edbe6ced45e7f2659386962aa76763a @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(45,49-45,64); use=FStar.ReflexiveTransitiveClosure.fst(45,49-45,64)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(45,49-45,64); use=FStar.ReflexiveTransitiveClosure.fst(45,49-45,64)
       (FStar.ReflexiveTransitiveClosure._closure0 @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0edbe6ced45e7f2659386962aa76763a @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0edbe6ced45e7f2659386962aa76763a))
  :named refinement_interpretation_Tm_refine_0edbe6ced45e7f2659386962aa76763a))
; haseq for Tm_refine_0edbe6ced45e7f2659386962aa76763a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(45,44-45,66); use=FStar.ReflexiveTransitiveClosure.fst(45,44-45,66)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0edbe6ced45e7f2659386962aa76763a @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_0edbe6ced45e7f2659386962aa76763a @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0edbe6ced45e7f2659386962aa76763a))
  :named haseqTm_refine_0edbe6ced45e7f2659386962aa76763a))
; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (x: a)
;   (y: a{FStar.ReflexiveTransitiveClosure._closure0 r x y}).
;   (* - Could not prove post-condition *)
;   FStar.Nonempty.nonempty (FStar.ReflexiveTransitiveClosure._closure r x y)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let get_squash’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___83))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel uu___83 @x0))
       (HasType @x2 @x0)
       (HasType @x3 (Tm_refine_0edbe6ced45e7f2659386962aa76763a uu___83 @x0 @x1 @x2)))
      ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(47,18-47,34)
      (or
       label_1
       ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(47,18-47,34)
       (Valid
        ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(47,18-47,34)
        (FStar.Nonempty.nonempty
         uu___83
         (FStar.ReflexiveTransitiveClosure._closure uu___83 @x0 @x1 @x2 @x3)))))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.get_squash, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.ReflexiveTransitiveClosure._closure0@tok (Universe) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.reflexive (Universe Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Tm_abs_2731b09397256d9a47374d9f82e2d034 (Term Universe Term) Term)
; r: binrel a -> x: a -> y: a -> prop
(declare-fun Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3 (Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; interpretation_Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure0; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(28,16-28,52); use=FStar.ReflexiveTransitiveClosure.fst(28,18-28,52)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3 @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(28,16-28,52); use=FStar.ReflexiveTransitiveClosure.fst(28,18-28,52)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 @x2)
          (HasType @x5 @x2))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(28,16-28,52); use=FStar.ReflexiveTransitiveClosure.fst(28,18-28,52)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3.2))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(28,16-28,52); use=FStar.ReflexiveTransitiveClosure.fst(28,18-28,52)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3.3))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(28,16-28,52); use=FStar.ReflexiveTransitiveClosure.fst(28,18-28,52)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3 @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3))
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
; Equation for FStar.ReflexiveTransitiveClosure.reflexive
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13); use=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
    :pattern ((FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
    :qid defn_equation_FStar.ReflexiveTransitiveClosure.reflexive))
  :named defn_equation_FStar.ReflexiveTransitiveClosure.reflexive))
; Equation for FStar.ReflexiveTransitiveClosure.reflexive
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13); use=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23)
        (Valid
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid equation_FStar.ReflexiveTransitiveClosure.reflexive.1)))
    :pattern ((FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
    :qid equation_FStar.ReflexiveTransitiveClosure.reflexive))
  :named equation_FStar.ReflexiveTransitiveClosure.reflexive))
; function token typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure0; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(28,4-28,13); use=FStar.ReflexiveTransitiveClosure.fst(28,4-28,13)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.ReflexiveTransitiveClosure._closure0@tok @u0)
     (Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3 @u0))
    :pattern ((FStar.ReflexiveTransitiveClosure._closure0@tok @u0))
    :qid function_token_typing_FStar.ReflexiveTransitiveClosure._closure0))
  :named function_token_typing_FStar.ReflexiveTransitiveClosure._closure0))
; interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0)
     (ApplyTT (ApplyTT @x3 @x0) @x0))
    :pattern ((ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
; kinding_Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure0; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(28,16-28,52); use=FStar.ReflexiveTransitiveClosure.fst(28,18-28,52)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3))
  :named kinding_Tm_arrow_30992e65c0ee6fefc5ff17e6489ae4a3))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23)
        (Valid
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2))))
    :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
  :named l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
; Name-token correspondence
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure._closure0; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(28,4-28,13); use=FStar.ReflexiveTransitiveClosure.fst(28,4-28,13)
  (forall ((@u0 Universe))
   (! ;; def=FStar.ReflexiveTransitiveClosure.fst(28,4-28,13); use=FStar.ReflexiveTransitiveClosure.fst(28,4-28,13)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure0@tok @u0) @x1) @x2)
         @x3)
        @x4)
       (FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure0@tok @u0) @x1) @x2)
          @x3)
         @x4))
      :pattern ((FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.ReflexiveTransitiveClosure._closure0.1))
    :pattern ((FStar.ReflexiveTransitiveClosure._closure0@tok @u0))
    :qid token_correspondence_FStar.ReflexiveTransitiveClosure._closure0))
  :named token_correspondence_FStar.ReflexiveTransitiveClosure._closure0))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13); use=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)))
     (HasType (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
    :qid typing_FStar.ReflexiveTransitiveClosure.reflexive))
  :named typing_FStar.ReflexiveTransitiveClosure.reflexive))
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
; typing_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2))
    :qid typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_515e2bbc57e34cef384d2373de3d3691 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_515e2bbc57e34cef384d2373de3d3691 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_515e2bbc57e34cef384d2373de3d3691 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_515e2bbc57e34cef384d2373de3d3691))
  :named refinement_kinding_Tm_refine_515e2bbc57e34cef384d2373de3d3691))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_515e2bbc57e34cef384d2373de3d3691 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.ReflexiveTransitiveClosure.fst(51,22-51,37); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fst(51,22-51,37); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
          (FStar.ReflexiveTransitiveClosure._closure0 @u2 @x3 @x4 @x5 @x5)))
        :qid refinement_interpretation_Tm_refine_515e2bbc57e34cef384d2373de3d3691.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_515e2bbc57e34cef384d2373de3d3691 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_515e2bbc57e34cef384d2373de3d3691))
  :named refinement_interpretation_Tm_refine_515e2bbc57e34cef384d2373de3d3691))
; haseq for Tm_refine_515e2bbc57e34cef384d2373de3d3691
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_515e2bbc57e34cef384d2373de3d3691 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_515e2bbc57e34cef384d2373de3d3691 @u0 @x1 @x2))))
    :qid haseqTm_refine_515e2bbc57e34cef384d2373de3d3691))
  :named haseqTm_refine_515e2bbc57e34cef384d2373de3d3691))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure0@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_f9f92ae896b2d4c05482b402b2182407))
  :named @kick_partial_app_f9f92ae896b2d4c05482b402b2182407))
; Encoding query formula : forall (a: Type) (r: FStar.ReflexiveTransitiveClosure.binrel a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.ReflexiveTransitiveClosure.reflexive (FStar.ReflexiveTransitiveClosure._closure0 r) ==>
;         p pure_result) ==>
;     (forall (b: Prims.squash (forall (x: a). FStar.ReflexiveTransitiveClosure._closure0 r x x))
;         (any_result: Prims.squash (forall (x: a). FStar.ReflexiveTransitiveClosure._closure0 r x x))
;       .
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let closure_reflexive’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.ReflexiveTransitiveClosure.fst(49,62-49,87); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
              (or
               label_2
               ;; def=FStar.ReflexiveTransitiveClosure.fst(49,62-49,87); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
               (Valid
                ;; def=FStar.ReflexiveTransitiveClosure.fst(49,62-49,87); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
                (FStar.ReflexiveTransitiveClosure.reflexive
                 a
                 @x0
                 (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure0@tok a) @x0) @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 (Tm_refine_515e2bbc57e34cef384d2373de3d3691 a @x0 @x1))
            ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (Tm_refine_515e2bbc57e34cef384d2373de3d3691 a @x0 @x1))
               ;; def=Prims.fst(419,90-419,102); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.ReflexiveTransitiveClosure.fst(51,2-51,66)
                (ApplyTT @x2 @x4)))
              :qid @query.4)))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.closure_reflexive, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Nonempty.nonempty_elim (Universe Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.transitive (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Tm_abs_cafb707b7f037edb87efddab40dde2b8 (Term Universe Term) Term)
(declare-fun Tm_abs_dee702e12f23a86ceb02d2057cb9c94e (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_e0f4762bfbd4803896d91b951f187426 (Term Universe Term Term) Term)
(declare-fun Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 (Universe) Term)
; Equation for FStar.ReflexiveTransitiveClosure.transitive
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14); use=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2)))
    :pattern ((FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))
    :qid defn_equation_FStar.ReflexiveTransitiveClosure.transitive))
  :named defn_equation_FStar.ReflexiveTransitiveClosure.transitive))
; Equation for FStar.ReflexiveTransitiveClosure.transitive
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14); use=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36); use=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36); use=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47); use=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47); use=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47)
          (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60)
        (Valid
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60)
         (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid equation_FStar.ReflexiveTransitiveClosure.transitive.1)))
    :pattern ((FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))
    :qid equation_FStar.ReflexiveTransitiveClosure.transitive))
  :named equation_FStar.ReflexiveTransitiveClosure.transitive))
; haseq for Tm_refine_c30d2f9420b3c7338e3f495ba85ace23
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(23,18-23,42); use=FStar.Nonempty.fsti(23,18-23,42)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0)))
     (Valid (Prims.hasEq (U_succ @u0) (Tm_type @u0))))
    :pattern ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0))))
    :qid haseqTm_refine_c30d2f9420b3c7338e3f495ba85ace23))
  :named haseqTm_refine_c30d2f9420b3c7338e3f495ba85ace23))
; interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,15-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,15-41,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
  :named interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
; interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.l_and (ApplyTT (ApplyTT @x3 @x4) @x5) (ApplyTT (ApplyTT @x3 @x5) @x0))
      (ApplyTT (ApplyTT @x3 @x4) @x0)))
    :pattern ((ApplyTT (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
  :named interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
; interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426))
  :named interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2)))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36); use=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36); use=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47); use=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47); use=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47)
          (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60)
        (Valid
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60)
         (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2))))
    :qid l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93))
  :named l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93))
; refinement_interpretation
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(23,18-23,42); use=FStar.Nonempty.fsti(23,18-23,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type @u2))
      ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.Nonempty.fsti(23,29-23,39)
      (Valid
       ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.Nonempty.fsti(23,29-23,39)
       (FStar.Nonempty.nonempty @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u2)))
    :qid refinement_interpretation_Tm_refine_c30d2f9420b3c7338e3f495ba85ace23))
  :named refinement_interpretation_Tm_refine_c30d2f9420b3c7338e3f495ba85ace23))
; refinement kinding
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(23,18-23,42); use=FStar.Nonempty.fsti(23,18-23,42)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_c30d2f9420b3c7338e3f495ba85ace23))
  :named refinement_kinding_Tm_refine_c30d2f9420b3c7338e3f495ba85ace23))
; free var typing
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(23,4-23,17); use=FStar.Nonempty.fsti(23,4-23,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0))
     (HasType (FStar.Nonempty.nonempty_elim @u0 @x1) @x1))
    :pattern ((FStar.Nonempty.nonempty_elim @u0 @x1))
    :qid typing_FStar.Nonempty.nonempty_elim))
  :named typing_FStar.Nonempty.nonempty_elim))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14); use=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)))
     (HasType (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))
    :qid typing_FStar.ReflexiveTransitiveClosure.transitive))
  :named typing_FStar.ReflexiveTransitiveClosure.transitive))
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
; typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,15-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,15-41,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x0 @u1 @x2))
    :qid typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
  :named typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
; typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
  :named typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
; typing_Tm_abs_e0f4762bfbd4803896d91b951f187426
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_e0f4762bfbd4803896d91b951f187426 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_e0f4762bfbd4803896d91b951f187426))
  :named typing_Tm_abs_e0f4762bfbd4803896d91b951f187426))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_74d7aa10f18b6d642a57364b214496a9 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(55,26-55,60); use=FStar.ReflexiveTransitiveClosure.fst(56,2-57,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_74d7aa10f18b6d642a57364b214496a9 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_74d7aa10f18b6d642a57364b214496a9 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_74d7aa10f18b6d642a57364b214496a9))
  :named refinement_kinding_Tm_refine_74d7aa10f18b6d642a57364b214496a9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(55,26-55,60); use=FStar.ReflexiveTransitiveClosure.fst(56,2-57,68)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_74d7aa10f18b6d642a57364b214496a9 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(55,26-55,41); use=FStar.ReflexiveTransitiveClosure.fst(56,2-57,68)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(55,26-55,41); use=FStar.ReflexiveTransitiveClosure.fst(56,2-57,68)
       (FStar.ReflexiveTransitiveClosure._closure0 @u2 @x3 @x4 @x5 @x6))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(55,45-55,60); use=FStar.ReflexiveTransitiveClosure.fst(56,2-57,68)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(55,45-55,60); use=FStar.ReflexiveTransitiveClosure.fst(56,2-57,68)
       (FStar.ReflexiveTransitiveClosure._closure0 @u2 @x3 @x4 @x6 @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_74d7aa10f18b6d642a57364b214496a9 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_74d7aa10f18b6d642a57364b214496a9))
  :named refinement_interpretation_Tm_refine_74d7aa10f18b6d642a57364b214496a9))
; haseq for Tm_refine_74d7aa10f18b6d642a57364b214496a9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(55,26-55,60); use=FStar.ReflexiveTransitiveClosure.fst(56,2-57,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_74d7aa10f18b6d642a57364b214496a9 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_74d7aa10f18b6d642a57364b214496a9 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_74d7aa10f18b6d642a57364b214496a9))
  :named haseqTm_refine_74d7aa10f18b6d642a57364b214496a9))

(declare-fun Tm_refine_a1863d48868d32d78497c983dd839069 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a1863d48868d32d78497c983dd839069 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a1863d48868d32d78497c983dd839069 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a1863d48868d32d78497c983dd839069))
  :named refinement_kinding_Tm_refine_a1863d48868d32d78497c983dd839069))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a1863d48868d32d78497c983dd839069 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 @x3)
          (HasType @x7 @x3)
          ;; def=FStar.ReflexiveTransitiveClosure.fst(55,26-55,41); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fst(55,26-55,41); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
           (FStar.ReflexiveTransitiveClosure._closure0 @u2 @x3 @x4 @x5 @x6))
          ;; def=FStar.ReflexiveTransitiveClosure.fst(55,45-55,60); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fst(55,45-55,60); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
           (FStar.ReflexiveTransitiveClosure._closure0 @u2 @x3 @x4 @x6 @x7)))
         ;; def=FStar.ReflexiveTransitiveClosure.fst(55,65-55,80); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fst(55,65-55,80); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
          (FStar.ReflexiveTransitiveClosure._closure0 @u2 @x3 @x4 @x5 @x7)))
        :qid refinement_interpretation_Tm_refine_a1863d48868d32d78497c983dd839069.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a1863d48868d32d78497c983dd839069 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a1863d48868d32d78497c983dd839069))
  :named refinement_interpretation_Tm_refine_a1863d48868d32d78497c983dd839069))
; haseq for Tm_refine_a1863d48868d32d78497c983dd839069
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a1863d48868d32d78497c983dd839069 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a1863d48868d32d78497c983dd839069 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a1863d48868d32d78497c983dd839069))
  :named haseqTm_refine_a1863d48868d32d78497c983dd839069))
; x: a -> squash (forall (y: a) (z: a). _closure0 r x y /\ _closure0 r y z ==> _closure0 r x z)
(declare-fun Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8 (Term Universe Term) Term)
; kinding_Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(54,24-54,25); use=FStar.ReflexiveTransitiveClosure.fst(54,24-57,68)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8))
  :named kinding_Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(54,24-54,25); use=FStar.ReflexiveTransitiveClosure.fst(54,24-57,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8 @x2 @u3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8 @x2 @u3 @x4)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8))
; interpretation_Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(54,24-54,25); use=FStar.ReflexiveTransitiveClosure.fst(54,24-57,68)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8 @x1 @u2 @x3))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(54,24-54,25); use=FStar.ReflexiveTransitiveClosure.fst(54,24-57,68)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_a1863d48868d32d78497c983dd839069 @u2 @x1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8 @x1 @u2 @x3)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8))
(declare-fun Tm_refine_c077b942f79a104889b498f3e1a2109e (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c077b942f79a104889b498f3e1a2109e @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c077b942f79a104889b498f3e1a2109e @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c077b942f79a104889b498f3e1a2109e))
  :named refinement_kinding_Tm_refine_c077b942f79a104889b498f3e1a2109e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c077b942f79a104889b498f3e1a2109e @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
         (forall ((@x6 Term) (@x7 Term))
          (! (implies
            (and
             (HasType @x6 @x3)
             (HasType @x7 @x3)
             ;; def=FStar.ReflexiveTransitiveClosure.fst(55,26-55,41); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
             (Valid
              ;; def=FStar.ReflexiveTransitiveClosure.fst(55,26-55,41); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
              (FStar.ReflexiveTransitiveClosure._closure0 @u2 @x3 @x4 @x5 @x6))
             ;; def=FStar.ReflexiveTransitiveClosure.fst(55,45-55,60); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
             (Valid
              ;; def=FStar.ReflexiveTransitiveClosure.fst(55,45-55,60); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
              (FStar.ReflexiveTransitiveClosure._closure0 @u2 @x3 @x4 @x6 @x7)))
            ;; def=FStar.ReflexiveTransitiveClosure.fst(55,65-55,80); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
            (Valid
             ;; def=FStar.ReflexiveTransitiveClosure.fst(55,65-55,80); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
             (FStar.ReflexiveTransitiveClosure._closure0 @u2 @x3 @x4 @x5 @x7)))
           :qid refinement_interpretation_Tm_refine_c077b942f79a104889b498f3e1a2109e.2)))
        :qid refinement_interpretation_Tm_refine_c077b942f79a104889b498f3e1a2109e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c077b942f79a104889b498f3e1a2109e @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c077b942f79a104889b498f3e1a2109e))
  :named refinement_interpretation_Tm_refine_c077b942f79a104889b498f3e1a2109e))
; haseq for Tm_refine_c077b942f79a104889b498f3e1a2109e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c077b942f79a104889b498f3e1a2109e @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c077b942f79a104889b498f3e1a2109e @u0 @x1 @x2))))
    :qid haseqTm_refine_c077b942f79a104889b498f3e1a2109e))
  :named haseqTm_refine_c077b942f79a104889b498f3e1a2109e))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure0@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_f9f92ae896b2d4c05482b402b2182407))
  :named @kick_partial_app_f9f92ae896b2d4c05482b402b2182407))
; Encoding query formula : forall (a: Type) (r: FStar.ReflexiveTransitiveClosure.binrel a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.ReflexiveTransitiveClosure.transitive (FStar.ReflexiveTransitiveClosure._closure0 r) ==>
;         p pure_result) ==>
;     (forall (x: a).
;         (* - Could not prove post-condition *)
;         forall (y: a).
;           (* - Could not prove post-condition *)
;           forall (z: a).
;             (* - Could not prove post-condition *)
;             forall (_:
;               Prims.squash (FStar.ReflexiveTransitiveClosure._closure0 r x y /\
;                   FStar.ReflexiveTransitiveClosure._closure0 r y z)).
;               (* - Could not prove post-condition *)
;               FStar.Nonempty.nonempty (FStar.ReflexiveTransitiveClosure._closure r x y) /\
;               (forall (return_val: a: Type{FStar.Nonempty.nonempty a}).
;                   return_val == FStar.ReflexiveTransitiveClosure._closure r x y ==>
;                   (forall (any_result: FStar.ReflexiveTransitiveClosure._closure r x y).
;                       FStar.Nonempty.nonempty_elim (FStar.ReflexiveTransitiveClosure._closure r x y) ==
;                       any_result ==>
;                       FStar.Nonempty.nonempty (FStar.ReflexiveTransitiveClosure._closure r y z)))) /\
;     (forall (any_result:
;         (x: a
;             -> Prims.squash (forall (y: a) (z: a).
;                     FStar.ReflexiveTransitiveClosure._closure0 r x y /\
;                     FStar.ReflexiveTransitiveClosure._closure0 r y z ==>
;                     FStar.ReflexiveTransitiveClosure._closure0 r x z)))
;         (any_result:
;         Prims.squash (forall (x: a) (y: a) (z: a).
;               FStar.ReflexiveTransitiveClosure._closure0 r x y /\
;               FStar.ReflexiveTransitiveClosure._closure0 r y z ==>
;               FStar.ReflexiveTransitiveClosure._closure0 r x z))
;         (any_result:
;         Prims.squash (forall (x: a) (y: a) (z: a).
;               FStar.ReflexiveTransitiveClosure._closure0 r x y /\
;               FStar.ReflexiveTransitiveClosure._closure0 r y z ==>
;               FStar.ReflexiveTransitiveClosure._closure0 r x z)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let closure_transitive’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.ReflexiveTransitiveClosure.fst(53,63-53,89); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
              (or
               label_2
               ;; def=FStar.ReflexiveTransitiveClosure.fst(53,63-53,89); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
               (Valid
                ;; def=FStar.ReflexiveTransitiveClosure.fst(53,63-53,89); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
                (FStar.ReflexiveTransitiveClosure.transitive
                 a
                 @x0
                 (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure0@tok a) @x0) @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
         (and
          ;; def=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 @x0)
             ;; def=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 @x0)
                ;; def=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 @x0)
                   ;; def=FStar.ReflexiveTransitiveClosure.fst(56,2-57,68); use=FStar.ReflexiveTransitiveClosure.fst(56,2-57,68)
                   (forall ((@x6 Term))
                    (! (implies
                      (HasType
                       @x6
                       (Tm_refine_74d7aa10f18b6d642a57364b214496a9 a @x0 @x1 @x3 @x4 @x5))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(57,2-57,68)
                      (and
                       ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(57,18-57,25)
                       (or
                        label_3
                        ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(57,18-57,25)
                        (Valid
                         ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(57,18-57,25)
                         (FStar.Nonempty.nonempty
                          a
                          (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x3 @x4))))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.ReflexiveTransitiveClosure.fst(57,2-57,68)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 a))
                           ;; def=Prims.fst(322,26-322,41); use=FStar.ReflexiveTransitiveClosure.fst(57,2-57,68)
                           (= @x7 (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x3 @x4)))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(57,2-57,68)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType
                               @x8
                               (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x3 @x4))
                              ;; def=FStar.ReflexiveTransitiveClosure.fst(57,2-57,68); use=FStar.ReflexiveTransitiveClosure.fst(57,2-57,68)
                              (=
                               (FStar.Nonempty.nonempty_elim
                                a
                                (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x3 @x4))
                               @x8))
                             ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(57,18-57,25)
                             (or
                              label_4
                              ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(57,18-57,25)
                              (Valid
                               ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(57,18-57,25)
                               (FStar.Nonempty.nonempty
                                a
                                (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x4 @x5)))))
                            :qid @query.8)))
                         :qid @query.7))))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 (Tm_arrow_8b6f5bb5d2f909f0763c61619b0e83c8 @x0 a @x1))
             ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 (Tm_refine_c077b942f79a104889b498f3e1a2109e a @x0 @x1))
                ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 (Tm_refine_c077b942f79a104889b498f3e1a2109e a @x0 @x1))
                   ;; def=Prims.fst(419,90-419,102); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.ReflexiveTransitiveClosure.fst(55,2-57,68)
                    (ApplyTT @x2 @x5)))
                  :qid @query.11)))
               :qid @query.10)))
            :qid @query.9))))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.closure_transitive, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.ReflexiveTransitiveClosure.preorder_rel (Universe Term Term) Term)
; Equation for FStar.ReflexiveTransitiveClosure.preorder_rel
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder_rel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16); use=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2)
     (Prims.l_and
      (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2)
      (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2)))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2))
    :qid defn_equation_FStar.ReflexiveTransitiveClosure.preorder_rel))
  :named defn_equation_FStar.ReflexiveTransitiveClosure.preorder_rel))
; Equation for FStar.ReflexiveTransitiveClosure.preorder_rel
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder_rel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16); use=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,33); use=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,33)
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,15); use=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,15)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,15); use=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,15)
       (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,19-44,33); use=FStar.ReflexiveTransitiveClosure.fsti(44,19-44,33)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,19-44,33); use=FStar.ReflexiveTransitiveClosure.fsti(44,19-44,33)
       (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2))
    :qid equation_FStar.ReflexiveTransitiveClosure.preorder_rel))
  :named equation_FStar.ReflexiveTransitiveClosure.preorder_rel))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder_rel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16); use=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)))
     (HasType (FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2))
    :qid typing_FStar.ReflexiveTransitiveClosure.preorder_rel))
  :named typing_FStar.ReflexiveTransitiveClosure.preorder_rel))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure0@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_f9f92ae896b2d4c05482b402b2182407))
  :named @kick_partial_app_f9f92ae896b2d4c05482b402b2182407))


; Encoding query formula : forall (a: Type) (r: FStar.ReflexiveTransitiveClosure.binrel a).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     FStar.ReflexiveTransitiveClosure.reflexive (FStar.ReflexiveTransitiveClosure._closure0 r) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.ReflexiveTransitiveClosure.transitive (FStar.ReflexiveTransitiveClosure._closure0 r) ==>
;         FStar.ReflexiveTransitiveClosure.preorder_rel (FStar.ReflexiveTransitiveClosure._closure0 r)
;     )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let closure’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.ReflexiveTransitiveClosure.fst(60,2-60,19)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.unit)
          ;; def=FStar.ReflexiveTransitiveClosure.fst(49,62-49,87); use=FStar.ReflexiveTransitiveClosure.fst(60,2-60,19)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fst(49,62-49,87); use=FStar.ReflexiveTransitiveClosure.fst(60,2-60,19)
           (FStar.ReflexiveTransitiveClosure.reflexive
            a
            @x0
            (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure0@tok a) @x0) @x1))))
         ;; def=Prims.fst(409,36-409,97); use=FStar.ReflexiveTransitiveClosure.fst(61,2-61,20)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.ReflexiveTransitiveClosure.fst(53,63-53,89); use=FStar.ReflexiveTransitiveClosure.fst(61,2-61,20)
             (Valid
              ;; def=FStar.ReflexiveTransitiveClosure.fst(53,63-53,89); use=FStar.ReflexiveTransitiveClosure.fst(61,2-61,20)
              (FStar.ReflexiveTransitiveClosure.transitive
               a
               @x0
               (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure0@tok a) @x0) @x1))))
            ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73); use=FStar.ReflexiveTransitiveClosure.fst(62,2-62,13)
            (or
             label_1
             ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73); use=FStar.ReflexiveTransitiveClosure.fst(62,2-62,13)
             (Valid
              ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73); use=FStar.ReflexiveTransitiveClosure.fst(62,2-62,13)
              (FStar.ReflexiveTransitiveClosure.preorder_rel
               a
               @x0
               (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure0@tok a) @x0) @x1)))))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.closure, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.ReflexiveTransitiveClosure.closure (Universe Term Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.closure@tok (Universe) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.preorder (Universe Term) Term)
; r: binrel a -> preorder a
(declare-fun Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 (Universe) Term)
(declare-fun Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 (Universe Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure0@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.ReflexiveTransitiveClosure._closure0 @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_557bf9101392dcb28f2fe65653146b0d))
  :named @kick_partial_app_557bf9101392dcb28f2fe65653146b0d))
; interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59); use=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59); use=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.ReflexiveTransitiveClosure.preorder @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59); use=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3))
; Equation for FStar.ReflexiveTransitiveClosure.closure
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11); use=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure._closure0@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid equation_FStar.ReflexiveTransitiveClosure.closure))
  :named equation_FStar.ReflexiveTransitiveClosure.closure))
; Equation for FStar.ReflexiveTransitiveClosure.preorder
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,5-46,13); use=FStar.ReflexiveTransitiveClosure.fsti(46,5-46,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.preorder @u0 @x1)
     (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder @u0 @x1))
    :qid equation_FStar.ReflexiveTransitiveClosure.preorder))
  :named equation_FStar.ReflexiveTransitiveClosure.preorder))
; function token typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11); use=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.ReflexiveTransitiveClosure.closure@tok @u0)
     (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u0))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure@tok @u0))
    :qid function_token_typing_FStar.ReflexiveTransitiveClosure.closure))
  :named function_token_typing_FStar.ReflexiveTransitiveClosure.closure))
; haseq for Tm_refine_e2000d527e85ef172327a7b41ca3dfb5
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74); use=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1))))
    :qid haseqTm_refine_e2000d527e85ef172327a7b41ca3dfb5))
  :named haseqTm_refine_e2000d527e85ef172327a7b41ca3dfb5))
; kinding_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59); use=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3))
  :named kinding_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3))
; refinement_interpretation
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74); use=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ReflexiveTransitiveClosure.binrel @u2 @x3))
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73); use=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73); use=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73)
       (FStar.ReflexiveTransitiveClosure.preorder_rel @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_e2000d527e85ef172327a7b41ca3dfb5))
  :named refinement_interpretation_Tm_refine_e2000d527e85ef172327a7b41ca3dfb5))
; refinement kinding
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74); use=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e2000d527e85ef172327a7b41ca3dfb5))
  :named refinement_kinding_Tm_refine_e2000d527e85ef172327a7b41ca3dfb5))
; Name-token correspondence
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11); use=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11)
  (forall ((@u0 Universe))
   (! ;; def=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11); use=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2)
       (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
      :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
      :qid token_correspondence_FStar.ReflexiveTransitiveClosure.closure.1))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure@tok @u0))
    :qid token_correspondence_FStar.ReflexiveTransitiveClosure.closure))
  :named token_correspondence_FStar.ReflexiveTransitiveClosure.closure))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11); use=FStar.ReflexiveTransitiveClosure.fst(59,4-59,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)))
     (HasType
      (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
      (FStar.ReflexiveTransitiveClosure.preorder @u0 @x1)))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid typing_FStar.ReflexiveTransitiveClosure.closure))
  :named typing_FStar.ReflexiveTransitiveClosure.closure))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,5-46,13); use=FStar.ReflexiveTransitiveClosure.fsti(46,5-46,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.ReflexiveTransitiveClosure.preorder @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder @u0 @x1))
    :qid typing_FStar.ReflexiveTransitiveClosure.preorder))
  :named typing_FStar.ReflexiveTransitiveClosure.preorder))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_a066686a500914fa91a34b63eba3c228))
  :named @kick_partial_app_a066686a500914fa91a34b63eba3c228))
; _: squash (r x y) -> squash (closure r x y)
(declare-fun Tm_arrow_5dd744454e07779af4b96156785a361a (Term Term Term Universe Term) Term)
; kinding_Tm_arrow_5dd744454e07779af4b96156785a361a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (HasType (Tm_arrow_5dd744454e07779af4b96156785a361a @x0 @x1 @x2 @u3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_5dd744454e07779af4b96156785a361a @x0 @x1 @x2 @u3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_5dd744454e07779af4b96156785a361a))
  :named kinding_Tm_arrow_5dd744454e07779af4b96156785a361a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5dd744454e07779af4b96156785a361a @x2 @x3 @x4 @u5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5dd744454e07779af4b96156785a361a @x2 @x3 @x4 @u5 @x6)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_5dd744454e07779af4b96156785a361a))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_5dd744454e07779af4b96156785a361a))
; interpretation_Tm_arrow_5dd744454e07779af4b96156785a361a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5dd744454e07779af4b96156785a361a @x1 @x2 @x3 @u4 @x5))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Prims.squash (ApplyTT (ApplyTT @x1 @x2) @x3)))
         (HasType
          (ApplyTT @x0 @x6)
          (Prims.squash
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u4) @x5) @x1)
             @x2)
            @x3))))
        :pattern ((ApplyTT @x0 @x6))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_5dd744454e07779af4b96156785a361a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5dd744454e07779af4b96156785a361a @x1 @x2 @x3 @u4 @x5)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_5dd744454e07779af4b96156785a361a))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_5dd744454e07779af4b96156785a361a))

(declare-fun Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac))
  :named refinement_kinding_Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
      (implies
       ;; def=FStar.ReflexiveTransitiveClosure.fst(65,12-65,17); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
       (Valid
        ;; def=FStar.ReflexiveTransitiveClosure.fst(65,12-65,17); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
        (ApplyTT (ApplyTT @x3 @x4) @x5))
       ;; def=FStar.ReflexiveTransitiveClosure.fst(65,22-65,35); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
       (Valid
        ;; def=FStar.ReflexiveTransitiveClosure.fst(65,22-65,35); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u2) @x6) @x3) @x4)
         @x5)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac))
  :named refinement_interpretation_Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac))
; haseq for Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_87c5a5b43ad65b3cf8e84b56284433ac))
  :named haseqTm_refine_87c5a5b43ad65b3cf8e84b56284433ac))



; Encoding query formula : forall (a: Type) (r: FStar.ReflexiveTransitiveClosure.binrel a) (x: a) (y: a{r x y}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.ReflexiveTransitiveClosure.closure r x y ==> p pure_result) ==>
;     (forall (_: Prims.squash (r x y)). (* - Could not prove post-condition *) r x y) /\
;     (forall (any_result:
;         (_: Prims.squash (r x y) -> Prims.squash (FStar.ReflexiveTransitiveClosure.closure r x y)))
;         (any_result: Prims.squash (r x y ==> FStar.ReflexiveTransitiveClosure.closure r x y))
;         (any_result: Prims.squash (r x y ==> FStar.ReflexiveTransitiveClosure.closure r x y)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let closure_step’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 a @x1 @x2 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.ReflexiveTransitiveClosure.fsti(55,20-55,33); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
              (or
               label_2
               ;; def=FStar.ReflexiveTransitiveClosure.fsti(55,20-55,33); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
               (Valid
                ;; def=FStar.ReflexiveTransitiveClosure.fsti(55,20-55,33); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok a) @x0) @x1)
                  @x2)
                 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
         (and
          ;; def=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (Prims.squash (ApplyTT (ApplyTT @x1 @x2) @x3)))
             ;; def=FStar.ReflexiveTransitiveClosure.fst(25,29-25,36); use=FStar.ReflexiveTransitiveClosure.fst(66,27-66,29)
             (or
              label_3
              ;; def=FStar.ReflexiveTransitiveClosure.fst(25,29-25,36); use=FStar.ReflexiveTransitiveClosure.fst(66,27-66,29)
              (Valid
               ;; def=FStar.ReflexiveTransitiveClosure.fst(25,29-25,36); use=FStar.ReflexiveTransitiveClosure.fst(66,27-66,29)
               (ApplyTT (ApplyTT @x1 @x2) @x3))))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (Tm_arrow_5dd744454e07779af4b96156785a361a @x1 @x2 @x3 a @x0))
             ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
             (forall ((@x6 Term))
              (! (implies
                (HasType @x6 (Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac a @x1 @x2 @x3 @x0))
                ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
                (forall ((@x7 Term))
                 (! (implies
                   (HasType @x7 (Tm_refine_87c5a5b43ad65b3cf8e84b56284433ac a @x1 @x2 @x3 @x0))
                   ;; def=Prims.fst(419,90-419,102); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.ReflexiveTransitiveClosure.fst(65,2-66,30)
                    (ApplyTT @x4 @x7)))
                  :qid @query.6)))
               :qid @query.5)))
            :qid @query.4))))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.closure_step, 1)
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
(declare-fun
 FStar.Pervasives.Mkdtuple3
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Mkdtuple3_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Mkdtuple3_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Mkdtuple3_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Mkdtuple3_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Mkdtuple3_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Mkdtuple3_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Mkdtuple3_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Mkdtuple3_@b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Mkdtuple3_@c (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.dtuple3 (Universe Universe Universe Term Term Term) Term)
; token
(declare-fun FStar.Pervasives.dtuple3@tok (Universe Universe Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.either (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.either@tok (Universe Universe) Term)
(declare-fun FStar.Pervasives.uu___is_Inl (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.uu___is_Inr (Universe Universe Term Term Term) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; x: a -> _: b x -> Prims.GTot Type
(declare-fun Tm_arrow_d03c051aa46936e82f072d79b53c705a (Term Term Universe Universe Universe) Term)
(declare-fun Tm_refine_5aa920a17995d0f61a4f940906701385 (Universe Term Term) Term)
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
; Discriminator definition
(define-fun is-FStar.Pervasives.Mkdtuple3 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 500)
  (=
   __@x0
   (FStar.Pervasives.Mkdtuple3
    (FStar.Pervasives.Mkdtuple3_@0 __@x0)
    (FStar.Pervasives.Mkdtuple3_@1 __@x0)
    (FStar.Pervasives.Mkdtuple3_@2 __@x0)
    (FStar.Pervasives.Mkdtuple3_@a __@x0)
    (FStar.Pervasives.Mkdtuple3_@b __@x0)
    (FStar.Pervasives.Mkdtuple3_@c __@x0)
    (FStar.Pervasives.Mkdtuple3_@_1 __@x0)
    (FStar.Pervasives.Mkdtuple3_@_2 __@x0)
    (FStar.Pervasives.Mkdtuple3_@_3 __@x0)))))
; interpretation_Tm_arrow_d03c051aa46936e82f072d79b53c705a
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(599,14-599,74); use=FStar.Pervasives.fsti(599,53-599,74)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x1 @x2 @u3 @u4 @u5))
     (and
      ;; def=FStar.Pervasives.fsti(599,14-599,74); use=FStar.Pervasives.fsti(599,53-599,74)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x6 @x1) (HasType @x7 (ApplyTT @x2 @x6)))
         (HasType (ApplyTT (ApplyTT @x0 @x6) @x7) (Tm_type @u3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Pervasives_interpretation_Tm_arrow_d03c051aa46936e82f072d79b53c705a.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.fsti(599,14-599,74); use=FStar.Pervasives.fsti(599,53-599,74)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 @x1) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Pervasives_interpretation_Tm_arrow_d03c051aa46936e82f072d79b53c705a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x1 @x2 @u3 @u4 @u5)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_d03c051aa46936e82f072d79b53c705a))
  :named FStar.Pervasives_interpretation_Tm_arrow_d03c051aa46936e82f072d79b53c705a))
; interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x1 @u2 @u3))
     (and
      ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (Tm_type @u2)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x1 @u2 @u3)))
    :qid Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
  :named Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
; Assumption: FStar.Pervasives.dtuple3__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.dtuple3__uu___haseq; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (forall ((@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u1 @u0))
        (HasType @x5 (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x3 @x4 @u2 @u0 @u1))
        (forall ((@x6 Term) (@x7 Term) (@x8 Term))
         (! (implies
           (and
            (HasType @x6 @x3)
            (HasType @x7 (ApplyTT @x4 @x6))
            (HasType @x8 (ApplyTT (ApplyTT @x5 @x6) @x7)))
           (and
            (Valid (Prims.hasEq @u0 @x3))
            (Valid (Prims.hasEq @u1 (ApplyTT @x4 @x6)))
            (Valid (Prims.hasEq @u2 (ApplyTT (ApplyTT @x5 @x6) @x7)))))
          :qid assumption_FStar.Pervasives.dtuple3__uu___haseq.2)))
       (Valid
        (Prims.hasEq (U_max (U_max @u0 @u2) @u1) (FStar.Pervasives.dtuple3 @u0 @u1 @u2 @x3 @x4 @x5))))
      :pattern
       ((Prims.hasEq (U_max (U_max @u0 @u2) @u1) (FStar.Pervasives.dtuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
      :qid assumption_FStar.Pervasives.dtuple3__uu___haseq.1))
    :qid assumption_FStar.Pervasives.dtuple3__uu___haseq))
  :named assumption_FStar.Pervasives.dtuple3__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(600,4-600,13); use=FStar.Pervasives.fsti(600,4-600,13)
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
   (! (= 500 (Term_constr_id (FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Pervasives.Mkdtuple3))
  :named constructor_distinct_FStar.Pervasives.Mkdtuple3))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(599,5-599,12); use=FStar.Pervasives.fsti(599,5-599,12)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 489 (Term_constr_id (FStar.Pervasives.dtuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.dtuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.dtuple3))
  :named constructor_distinct_FStar.Pervasives.dtuple3))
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
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(600,4-600,13); use=FStar.Pervasives.fsti(600,4-600,13)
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
      (FStar.Pervasives.Mkdtuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.dtuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x10 @u2 @u1))
      (HasTypeFuel @u0 @x12 (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x10 @x11 @u3 @u1 @u2))
      (HasTypeFuel @u0 @x7 @x10)
      (HasTypeFuel @u0 @x8 (ApplyTT @x11 @x7))
      (HasTypeFuel @u0 @x9 (ApplyTT (ApplyTT @x12 @x7) @x8))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Mkdtuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.dtuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid data_elim_FStar.Pervasives.Mkdtuple3))
  :named data_elim_FStar.Pervasives.Mkdtuple3))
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
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(600,4-600,13); use=FStar.Pervasives.fsti(600,4-600,13)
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
      (HasTypeFuel @u0 @x5 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x4 @u2 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x4 @x5 @u3 @u1 @u2))
      (HasTypeFuel @u0 @x7 @x4)
      (HasTypeFuel @u0 @x8 (ApplyTT @x5 @x7))
      (HasTypeFuel @u0 @x9 (ApplyTT (ApplyTT @x6 @x7) @x8)))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Mkdtuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.dtuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Mkdtuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.dtuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :qid data_typing_intro_FStar.Pervasives.Mkdtuple3@tok))
  :named data_typing_intro_FStar.Pervasives.Mkdtuple3@tok))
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
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (= 490 (Term_constr_id (FStar.Pervasives.dtuple3@tok @u0 @u1 @u2)))
    :pattern ((FStar.Pervasives.dtuple3@tok @u0 @u1 @u2))
    :qid fresh_token_FStar.Pervasives.dtuple3@tok))
  :named fresh_token_FStar.Pervasives.dtuple3@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 442 (Term_constr_id (FStar.Pervasives.either@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.either@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.either@tok))
  :named fresh_token_FStar.Pervasives.either@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(599,5-599,12); use=FStar.Pervasives.fsti(599,5-599,12)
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
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.dtuple3 @u2 @u3 @u4 @x5 @x6 @x7))
     (and
      (is-FStar.Pervasives.Mkdtuple3 @x1)
      (= @u2 (FStar.Pervasives.Mkdtuple3_@0 @x1))
      (= @u3 (FStar.Pervasives.Mkdtuple3_@1 @x1))
      (= @u4 (FStar.Pervasives.Mkdtuple3_@2 @x1))
      (= @x5 (FStar.Pervasives.Mkdtuple3_@a @x1))
      (= @x6 (FStar.Pervasives.Mkdtuple3_@b @x1))
      (= @x7 (FStar.Pervasives.Mkdtuple3_@c @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Pervasives.dtuple3 @u2 @u3 @u4 @x5 @x6 @x7)))
    :qid fuel_guarded_inversion_FStar.Pervasives.dtuple3))
  :named fuel_guarded_inversion_FStar.Pervasives.dtuple3))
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
; haseq for Tm_refine_5aa920a17995d0f61a4f940906701385
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2))))
    :qid haseqTm_refine_5aa920a17995d0f61a4f940906701385))
  :named haseqTm_refine_5aa920a17995d0f61a4f940906701385))
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! (and
   ;; def=FStar.Pervasives.fsti(599,5-599,12); use=FStar.Pervasives.fsti(599,5-599,12)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
    (! (IsTotFun (FStar.Pervasives.dtuple3@tok @u0 @u1 @u2))
     :pattern ((FStar.Pervasives.dtuple3@tok @u0 @u1 @u2))
     :qid kinding_FStar.Pervasives.dtuple3@tok))
   ;; def=FStar.Pervasives.fsti(599,5-599,12); use=FStar.Pervasives.fsti(599,5-599,12)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.dtuple3@tok @u0 @u1 @u2) @x3))
     :pattern ((ApplyTT (FStar.Pervasives.dtuple3@tok @u0 @u1 @u2) @x3))
     :qid kinding_FStar.Pervasives.dtuple3@tok.1))
   ;; def=FStar.Pervasives.fsti(599,5-599,12); use=FStar.Pervasives.fsti(599,5-599,12)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Pervasives.dtuple3@tok @u0 @u1 @u2) @x3) @x4))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.dtuple3@tok @u0 @u1 @u2) @x3) @x4))
     :qid kinding_FStar.Pervasives.dtuple3@tok.2))
   ;; def=FStar.Pervasives.fsti(599,5-599,12); use=FStar.Pervasives.fsti(599,5-599,12)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x3 (Tm_type @u0))
       (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u1 @u0))
       (HasType @x5 (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x3 @x4 @u2 @u0 @u1)))
      (HasType
       (FStar.Pervasives.dtuple3 @u0 @u1 @u2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 @u2) @u1))))
     :pattern ((FStar.Pervasives.dtuple3 @u0 @u1 @u2 @x3 @x4 @x5))
     :qid kinding_FStar.Pervasives.dtuple3@tok.3)))
  :named kinding_FStar.Pervasives.dtuple3@tok))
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
; kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2)
     (Tm_type (U_max @u2 (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2)
       (Tm_type (U_max @u2 (U_succ @u1)))))
    :qid kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
  :named kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
; kinding_Tm_arrow_d03c051aa46936e82f072d79b53c705a
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(599,14-599,74); use=FStar.Pervasives.fsti(599,53-599,74)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (HasType
     (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x0 @x1 @u2 @u3 @u4)
     (Tm_type (U_max (U_max @u3 (U_succ @u2)) @u4)))
    :pattern
     ((HasType
       (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x0 @x1 @u2 @u3 @u4)
       (Tm_type (U_max (U_max @u3 (U_succ @u2)) @u4))))
    :qid kinding_Tm_arrow_d03c051aa46936e82f072d79b53c705a))
  :named kinding_Tm_arrow_d03c051aa46936e82f072d79b53c705a))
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
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(600,4-600,13); use=FStar.Pervasives.fsti(600,4-600,13)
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
     (FStar.Pervasives.Mkdtuple3_@0 (FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Mkdtuple3_@0))
  :named projection_inverse_FStar.Pervasives.Mkdtuple3_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(600,4-600,13); use=FStar.Pervasives.fsti(600,4-600,13)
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
     (FStar.Pervasives.Mkdtuple3_@1 (FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u1)
    :pattern ((FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Mkdtuple3_@1))
  :named projection_inverse_FStar.Pervasives.Mkdtuple3_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(600,4-600,13); use=FStar.Pervasives.fsti(600,4-600,13)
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
     (FStar.Pervasives.Mkdtuple3_@2 (FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u2)
    :pattern ((FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Mkdtuple3_@2))
  :named projection_inverse_FStar.Pervasives.Mkdtuple3_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(600,4-600,13); use=FStar.Pervasives.fsti(600,4-600,13)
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
     (FStar.Pervasives.Mkdtuple3_@_1
      (FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Mkdtuple3_@_1))
  :named projection_inverse_FStar.Pervasives.Mkdtuple3_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(600,4-600,13); use=FStar.Pervasives.fsti(600,4-600,13)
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
     (FStar.Pervasives.Mkdtuple3_@_2
      (FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Mkdtuple3_@_2))
  :named projection_inverse_FStar.Pervasives.Mkdtuple3_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(600,4-600,13); use=FStar.Pervasives.fsti(600,4-600,13)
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
     (FStar.Pervasives.Mkdtuple3_@_3
      (FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Mkdtuple3_@_3))
  :named projection_inverse_FStar.Pervasives.Mkdtuple3_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(600,4-600,13); use=FStar.Pervasives.fsti(600,4-600,13)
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
     (FStar.Pervasives.Mkdtuple3_@a (FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Mkdtuple3_@a))
  :named projection_inverse_FStar.Pervasives.Mkdtuple3_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(600,4-600,13); use=FStar.Pervasives.fsti(600,4-600,13)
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
     (FStar.Pervasives.Mkdtuple3_@b (FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Mkdtuple3_@b))
  :named projection_inverse_FStar.Pervasives.Mkdtuple3_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(600,4-600,13); use=FStar.Pervasives.fsti(600,4-600,13)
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
     (FStar.Pervasives.Mkdtuple3_@c (FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((FStar.Pervasives.Mkdtuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Mkdtuple3_@c))
  :named projection_inverse_FStar.Pervasives.Mkdtuple3_@c))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
      (= @x3 @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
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
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(600,4-600,13); use=FStar.Pervasives.fsti(600,4-600,13)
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
      (FStar.Pervasives.Mkdtuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.dtuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Pervasives.Mkdtuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Pervasives.Mkdtuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Pervasives.Mkdtuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Mkdtuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.dtuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid subterm_ordering_FStar.Pervasives.Mkdtuple3))
  :named subterm_ordering_FStar.Pervasives.Mkdtuple3))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(599,5-599,12); use=FStar.Pervasives.fsti(599,5-599,12)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.dtuple3@tok @u0 @u1 @u2) @x3) @x4) @x5)
     (FStar.Pervasives.dtuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.dtuple3@tok @u0 @u1 @u2) @x3) @x4) @x5))
    :pattern ((FStar.Pervasives.dtuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid token_correspondence_FStar.Pervasives.dtuple3@tok))
  :named token_correspondence_FStar.Pervasives.dtuple3@tok))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___1647 () Universe)
; a : Type (Type)
(declare-fun x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1 () Term)
; binder_x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
;;; Fact-ids: 
(assert
 (! (HasType x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1 (Tm_type uu___1647))
  :named binder_x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1))
; r : FStar.ReflexiveTransitiveClosure.binrel a (FStar.ReflexiveTransitiveClosure.binrel a)
(declare-fun x_1e9e5f472bd3045e3f889b0e41821f17_2 () Term)
; binder_x_1e9e5f472bd3045e3f889b0e41821f17_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_1e9e5f472bd3045e3f889b0e41821f17_2
   (FStar.ReflexiveTransitiveClosure.binrel uu___1647 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1))
  :named binder_x_1e9e5f472bd3045e3f889b0e41821f17_2))
; x : a (a)
(declare-fun x_7b3175a338288b12ab47b5ee7b9de14c_3 () Term)
; binder_x_7b3175a338288b12ab47b5ee7b9de14c_3
;;; Fact-ids: 
(assert
 (! (HasType x_7b3175a338288b12ab47b5ee7b9de14c_3 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
  :named binder_x_7b3175a338288b12ab47b5ee7b9de14c_3))
; y : a (a)
(declare-fun x_7b3175a338288b12ab47b5ee7b9de14c_4 () Term)
; binder_x_7b3175a338288b12ab47b5ee7b9de14c_4
;;; Fact-ids: 
(assert
 (! (HasType x_7b3175a338288b12ab47b5ee7b9de14c_4 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
  :named binder_x_7b3175a338288b12ab47b5ee7b9de14c_4))
; xy : FStar.ReflexiveTransitiveClosure._closure r x y (FStar.ReflexiveTransitiveClosure._closure r x y)
(declare-fun x_99ece6c61cedb9b912dbc44c80a138ab_5 () Term)
; binder_x_99ece6c61cedb9b912dbc44c80a138ab_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_99ece6c61cedb9b912dbc44c80a138ab_5
   (FStar.ReflexiveTransitiveClosure._closure
    uu___1647
    x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
    x_1e9e5f472bd3045e3f889b0e41821f17_2
    x_7b3175a338288b12ab47b5ee7b9de14c_3
    x_7b3175a338288b12ab47b5ee7b9de14c_4))
  :named binder_x_99ece6c61cedb9b912dbc44c80a138ab_5))
(declare-fun Tm_refine_96fcc05305784455765109e9c407a69f (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(69,5-88,33); use=FStar.ReflexiveTransitiveClosure.fst(69,5-88,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_96fcc05305784455765109e9c407a69f @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_96fcc05305784455765109e9c407a69f @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_96fcc05305784455765109e9c407a69f))
  :named refinement_kinding_Tm_refine_96fcc05305784455765109e9c407a69f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(69,5-88,33); use=FStar.ReflexiveTransitiveClosure.fst(69,5-88,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_96fcc05305784455765109e9c407a69f @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ReflexiveTransitiveClosure._closure @u2 @x3 @x4 @x5 @x6))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
       (Prims.precedes
        @u2
        @u2
        (FStar.ReflexiveTransitiveClosure._closure @u2 @x3 @x4 @x5 @x6)
        (FStar.ReflexiveTransitiveClosure._closure
         @u2
         x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
         x_1e9e5f472bd3045e3f889b0e41821f17_2
         x_7b3175a338288b12ab47b5ee7b9de14c_3
         x_7b3175a338288b12ab47b5ee7b9de14c_4)
        @x1
        x_99ece6c61cedb9b912dbc44c80a138ab_5))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_96fcc05305784455765109e9c407a69f @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_96fcc05305784455765109e9c407a69f))
  :named refinement_interpretation_Tm_refine_96fcc05305784455765109e9c407a69f))
; haseq for Tm_refine_96fcc05305784455765109e9c407a69f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(69,5-88,33); use=FStar.ReflexiveTransitiveClosure.fst(69,5-88,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_96fcc05305784455765109e9c407a69f @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_96fcc05305784455765109e9c407a69f @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_96fcc05305784455765109e9c407a69f))
  :named haseqTm_refine_96fcc05305784455765109e9c407a69f))
(declare-fun
 FStar.ReflexiveTransitiveClosure.closure_one_aux
 (Universe Term Term Term Term Term)
 Term)


; z: a -> Prims.GTot Type0
(declare-fun Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f (Term Universe) Term)
; kinding_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-68,23); use=FStar.ReflexiveTransitiveClosure.fst(71,16-71,55)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x0 @u1)
     (Tm_type (U_max (U_succ U_zero) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x0 @u1)
       (Tm_type (U_max (U_succ U_zero) @u1))))
    :qid kinding_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
  :named kinding_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-68,23); use=FStar.ReflexiveTransitiveClosure.fst(71,16-71,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x2 @u3)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
; interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-68,23); use=FStar.ReflexiveTransitiveClosure.fst(71,16-71,55)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x1 @u2))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-68,23); use=FStar.ReflexiveTransitiveClosure.fst(71,16-71,55)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x1 @u2)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
(declare-fun Tm_abs_f8b4889e6297341f85c274ac221ea36c (Term Universe Term Term) Term)
; typing_Tm_abs_f8b4889e6297341f85c274ac221ea36c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-71,37); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x0 @u1 @x2 @x3)
     (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x0 @u1))
    :pattern ((Tm_abs_f8b4889e6297341f85c274ac221ea36c @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_f8b4889e6297341f85c274ac221ea36c))
  :named typing_Tm_abs_f8b4889e6297341f85c274ac221ea36c))
; interpretation_Tm_abs_f8b4889e6297341f85c274ac221ea36c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-71,37); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x1 @u2 @x3 @x4) @x0)
     (Prims.squash (ApplyTT (ApplyTT @x3 @x4) @x0)))
    :pattern ((ApplyTT (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_f8b4889e6297341f85c274ac221ea36c))
  :named interpretation_Tm_abs_f8b4889e6297341f85c274ac221ea36c))
; z: a -> _: squash (r x z) -> Prims.GTot Type
(declare-fun Tm_arrow_7438855414b42c0cf44e171a2861a6de (Term Term Term Universe) Term)
; kinding_Tm_arrow_7438855414b42c0cf44e171a2861a6de
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-71,37); use=FStar.ReflexiveTransitiveClosure.fst(71,16-73,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_7438855414b42c0cf44e171a2861a6de @x0 @x1 @x2 @u3) (Tm_type (U_succ @u3)))
    :pattern
     ((HasType (Tm_arrow_7438855414b42c0cf44e171a2861a6de @x0 @x1 @x2 @u3) (Tm_type (U_succ @u3))))
    :qid kinding_Tm_arrow_7438855414b42c0cf44e171a2861a6de))
  :named kinding_Tm_arrow_7438855414b42c0cf44e171a2861a6de))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-71,37); use=FStar.ReflexiveTransitiveClosure.fst(71,16-73,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7438855414b42c0cf44e171a2861a6de @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7438855414b42c0cf44e171a2861a6de @x2 @x3 @x4 @u5)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_7438855414b42c0cf44e171a2861a6de))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_7438855414b42c0cf44e171a2861a6de))
; interpretation_Tm_arrow_7438855414b42c0cf44e171a2861a6de
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-71,37); use=FStar.ReflexiveTransitiveClosure.fst(71,16-73,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7438855414b42c0cf44e171a2861a6de @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-71,37); use=FStar.ReflexiveTransitiveClosure.fst(71,16-73,23)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 (Prims.squash (ApplyTT (ApplyTT @x2 @x3) @x5))))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) (Tm_type @u4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_7438855414b42c0cf44e171a2861a6de.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-71,37); use=FStar.ReflexiveTransitiveClosure.fst(71,16-73,23)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_7438855414b42c0cf44e171a2861a6de.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7438855414b42c0cf44e171a2861a6de @x1 @x2 @x3 @u4)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_7438855414b42c0cf44e171a2861a6de))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_7438855414b42c0cf44e171a2861a6de))
(declare-fun Tm_abs_538cf35508bcc87d5abd0e303dc9b43c (Term Term Term Universe Term) Term)
; typing_Tm_abs_538cf35508bcc87d5abd0e303dc9b43c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,40-71,54); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x0 @x1 @x2 @u3 @x4)
     (Tm_arrow_7438855414b42c0cf44e171a2861a6de @x0 @x1 @x2 @u3))
    :pattern ((Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x0 @x1 @x2 @u3 @x4))
    :qid typing_Tm_abs_538cf35508bcc87d5abd0e303dc9b43c))
  :named typing_Tm_abs_538cf35508bcc87d5abd0e303dc9b43c))
; interpretation_Tm_abs_538cf35508bcc87d5abd0e303dc9b43c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,40-71,54); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@x6 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x2 @x3 @x4 @u5 @x6) @x0) @x1)
     (FStar.ReflexiveTransitiveClosure._closure @u5 @x2 @x3 @x0 @x6))
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x2 @x3 @x4 @u5 @x6) @x0) @x1))
    :qid interpretation_Tm_abs_538cf35508bcc87d5abd0e303dc9b43c))
  :named interpretation_Tm_abs_538cf35508bcc87d5abd0e303dc9b43c))
; r: binrel a -> x: a -> y: a -> xy: _closure r x y {xy << xy}   -> Tot (either (squash (x == y)) (z: a & _: squash (r x z) & _closure r z y))
(declare-fun Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2 (Universe) Term)
; kinding_Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-88,33); use=FStar.ReflexiveTransitiveClosure.fst(68,56-88,33)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2))
  :named kinding_Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-88,33); use=FStar.ReflexiveTransitiveClosure.fst(68,56-88,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2 @u2)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2))
; interpretation_Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-88,33); use=FStar.ReflexiveTransitiveClosure.fst(68,56-88,33)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2 @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-88,33); use=FStar.ReflexiveTransitiveClosure.fst(68,56-88,33)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 @x2)
          (HasType @x5 @x2)
          (HasType @x6 (Tm_refine_96fcc05305784455765109e9c407a69f @u1 @x2 @x3 @x4 @x5)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)
          (FStar.Pervasives.either
           U_zero
           @u1
           (Tm_refine_5aa920a17995d0f61a4f940906701385 @u1 @x4 @x5)
           (FStar.Pervasives.dtuple3
            @u1
            U_zero
            @u1
            @x2
            (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x2 @u1 @x3 @x4)
            (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x2 @x3 @x4 @u1 @x5)))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-88,33); use=FStar.ReflexiveTransitiveClosure.fst(68,56-88,33)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2.2))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-88,33); use=FStar.ReflexiveTransitiveClosure.fst(68,56-88,33)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2.3))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-88,33); use=FStar.ReflexiveTransitiveClosure.fst(68,56-88,33)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2.4))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(68,22-88,33); use=FStar.ReflexiveTransitiveClosure.fst(68,56-88,33)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 @x2)
          (HasType @x5 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2 @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2))
(declare-fun FStar.ReflexiveTransitiveClosure.closure_one_aux@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@u0 Universe))
   (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure_one_aux@tok @u0) @x1) @x2)
          @x3)
         @x4)
        @x5)
       (FStar.ReflexiveTransitiveClosure.closure_one_aux @u0 @x1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure_one_aux@tok @u0) @x1) @x2)
           @x3)
          @x4)
         @x5))
      :pattern ((FStar.ReflexiveTransitiveClosure.closure_one_aux @u0 @x1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.ReflexiveTransitiveClosure.closure_one_aux.1))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure_one_aux@tok @u0))
    :qid token_correspondence_FStar.ReflexiveTransitiveClosure.closure_one_aux))
  :named token_correspondence_FStar.ReflexiveTransitiveClosure.closure_one_aux))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.ReflexiveTransitiveClosure.closure_one_aux@tok @u0)
     (Tm_arrow_996c5fd4d224509da863a8eb10a1c3b2 @u0))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure_one_aux@tok @u0))
    :qid function_token_typing_FStar.ReflexiveTransitiveClosure.closure_one_aux))
  :named function_token_typing_FStar.ReflexiveTransitiveClosure.closure_one_aux))





; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 (Tm_refine_96fcc05305784455765109e9c407a69f @u0 @x1 @x2 @x3 @x4)))
     (HasType
      (FStar.ReflexiveTransitiveClosure.closure_one_aux @u0 @x1 @x2 @x3 @x4 @x5)
      (FStar.Pervasives.either
       U_zero
       @u0
       (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x3 @x4)
       (FStar.Pervasives.dtuple3
        @u0
        U_zero
        @u0
        @x1
        (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x1 @u0 @x2 @x3)
        (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x1 @x2 @x3 @u0 @x4)))))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure_one_aux @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.ReflexiveTransitiveClosure.closure_one_aux))
  :named typing_FStar.ReflexiveTransitiveClosure.closure_one_aux))
(declare-fun label_17 () Bool)
(declare-fun label_16 () Bool)
(declare-fun label_15 () Bool)
(declare-fun label_14 () Bool)
(declare-fun label_13 () Bool)
(declare-fun label_12 () Bool)
(declare-fun label_11 () Bool)
(declare-fun label_10 () Bool)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d7efad9dbc8be445d09136690944caea (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(70,25-70,33); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_d7efad9dbc8be445d09136690944caea @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d7efad9dbc8be445d09136690944caea @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d7efad9dbc8be445d09136690944caea))
  :named refinement_kinding_Tm_refine_d7efad9dbc8be445d09136690944caea))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(70,25-70,33); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d7efad9dbc8be445d09136690944caea @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(70,25-70,33); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
      (= x_7b3175a338288b12ab47b5ee7b9de14c_3 x_7b3175a338288b12ab47b5ee7b9de14c_4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d7efad9dbc8be445d09136690944caea @u2)))
    :qid refinement_interpretation_Tm_refine_d7efad9dbc8be445d09136690944caea))
  :named refinement_interpretation_Tm_refine_d7efad9dbc8be445d09136690944caea))
; haseq for Tm_refine_d7efad9dbc8be445d09136690944caea
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(70,25-70,33); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d7efad9dbc8be445d09136690944caea @u0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d7efad9dbc8be445d09136690944caea @u0))))
    :qid haseqTm_refine_d7efad9dbc8be445d09136690944caea))
  :named haseqTm_refine_d7efad9dbc8be445d09136690944caea))
; z: a -> Prims.GTot Type0
(declare-fun Tm_arrow_cefbbf7df292f124eb24268c17912576 (Universe) Term)
; kinding_Tm_arrow_cefbbf7df292f124eb24268c17912576
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,25-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-88,33)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_cefbbf7df292f124eb24268c17912576 @u0) (Tm_type (U_max (U_succ U_zero) @u0)))
    :pattern
     ((HasType (Tm_arrow_cefbbf7df292f124eb24268c17912576 @u0) (Tm_type (U_max (U_succ U_zero) @u0))))
    :qid kinding_Tm_arrow_cefbbf7df292f124eb24268c17912576))
  :named kinding_Tm_arrow_cefbbf7df292f124eb24268c17912576))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,25-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-88,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_cefbbf7df292f124eb24268c17912576 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_cefbbf7df292f124eb24268c17912576 @u2)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_cefbbf7df292f124eb24268c17912576))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_cefbbf7df292f124eb24268c17912576))
; interpretation_Tm_arrow_cefbbf7df292f124eb24268c17912576
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,25-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-88,33)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cefbbf7df292f124eb24268c17912576 @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(73,25-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-88,33)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
         (HasType (ApplyTT @x0 @x2) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_cefbbf7df292f124eb24268c17912576.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cefbbf7df292f124eb24268c17912576 @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_cefbbf7df292f124eb24268c17912576))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_cefbbf7df292f124eb24268c17912576))
(declare-fun Tm_abs_377c5644528cbf5d2c1be785cc11de30 (Universe) Term)
; typing_Tm_abs_377c5644528cbf5d2c1be785cc11de30
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-71,37); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_377c5644528cbf5d2c1be785cc11de30 @u0)
     (Tm_arrow_cefbbf7df292f124eb24268c17912576 @u0))
    :pattern ((Tm_abs_377c5644528cbf5d2c1be785cc11de30 @u0))
    :qid typing_Tm_abs_377c5644528cbf5d2c1be785cc11de30))
  :named typing_Tm_abs_377c5644528cbf5d2c1be785cc11de30))
; interpretation_Tm_abs_377c5644528cbf5d2c1be785cc11de30
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-71,37); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_377c5644528cbf5d2c1be785cc11de30 @u1) @x0)
     (Prims.squash
      (ApplyTT
       (ApplyTT x_1e9e5f472bd3045e3f889b0e41821f17_2 x_7b3175a338288b12ab47b5ee7b9de14c_3)
       @x0)))
    :pattern ((ApplyTT (Tm_abs_377c5644528cbf5d2c1be785cc11de30 @u1) @x0))
    :qid interpretation_Tm_abs_377c5644528cbf5d2c1be785cc11de30))
  :named interpretation_Tm_abs_377c5644528cbf5d2c1be785cc11de30))
; z: a -> _: squash (r x z) -> Prims.GTot Type
(declare-fun Tm_arrow_d312371efba45a9076ad69b7a19471f0 (Universe) Term)
; kinding_Tm_arrow_d312371efba45a9076ad69b7a19471f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-88,33)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d312371efba45a9076ad69b7a19471f0 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d312371efba45a9076ad69b7a19471f0 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d312371efba45a9076ad69b7a19471f0))
  :named kinding_Tm_arrow_d312371efba45a9076ad69b7a19471f0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-88,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d312371efba45a9076ad69b7a19471f0 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d312371efba45a9076ad69b7a19471f0 @u2)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_d312371efba45a9076ad69b7a19471f0))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_d312371efba45a9076ad69b7a19471f0))
; interpretation_Tm_arrow_d312371efba45a9076ad69b7a19471f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-88,33)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d312371efba45a9076ad69b7a19471f0 @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-88,33)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
          (HasType
           @x3
           (Prims.squash
            (ApplyTT
             (ApplyTT x_1e9e5f472bd3045e3f889b0e41821f17_2 x_7b3175a338288b12ab47b5ee7b9de14c_3)
             @x2))))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (Tm_type @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_d312371efba45a9076ad69b7a19471f0.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-88,33)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_d312371efba45a9076ad69b7a19471f0.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d312371efba45a9076ad69b7a19471f0 @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_d312371efba45a9076ad69b7a19471f0))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_d312371efba45a9076ad69b7a19471f0))
(declare-fun Tm_abs_4b4509a971071f7c60c66534e552efb2 (Universe) Term)
; typing_Tm_abs_4b4509a971071f7c60c66534e552efb2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,40-71,54); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_4b4509a971071f7c60c66534e552efb2 @u0)
     (Tm_arrow_d312371efba45a9076ad69b7a19471f0 @u0))
    :pattern ((Tm_abs_4b4509a971071f7c60c66534e552efb2 @u0))
    :qid typing_Tm_abs_4b4509a971071f7c60c66534e552efb2))
  :named typing_Tm_abs_4b4509a971071f7c60c66534e552efb2))
; interpretation_Tm_abs_4b4509a971071f7c60c66534e552efb2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,40-71,54); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_4b4509a971071f7c60c66534e552efb2 @u2) @x0) @x1)
     (FStar.ReflexiveTransitiveClosure._closure
      @u2
      x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
      x_1e9e5f472bd3045e3f889b0e41821f17_2
      @x0
      x_7b3175a338288b12ab47b5ee7b9de14c_4))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_4b4509a971071f7c60c66534e552efb2 @u2) @x0) @x1))
    :qid interpretation_Tm_abs_4b4509a971071f7c60c66534e552efb2))
  :named interpretation_Tm_abs_4b4509a971071f7c60c66534e552efb2))


(declare-fun Tm_abs_7254e4b5321392f7c8fab7959b815051 (Universe Term) Term)
; typing_Tm_abs_7254e4b5321392f7c8fab7959b815051
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-71,37); use=FStar.ReflexiveTransitiveClosure.fst(78,10-78,25)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_7254e4b5321392f7c8fab7959b815051 @u0 @x1)
     (Tm_arrow_cefbbf7df292f124eb24268c17912576 @u0))
    :pattern ((Tm_abs_7254e4b5321392f7c8fab7959b815051 @u0 @x1))
    :qid typing_Tm_abs_7254e4b5321392f7c8fab7959b815051))
  :named typing_Tm_abs_7254e4b5321392f7c8fab7959b815051))
; interpretation_Tm_abs_7254e4b5321392f7c8fab7959b815051
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-71,37); use=FStar.ReflexiveTransitiveClosure.fst(78,10-78,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_7254e4b5321392f7c8fab7959b815051 @u1 @x2) @x0)
     (Prims.squash (ApplyTT (ApplyTT x_1e9e5f472bd3045e3f889b0e41821f17_2 @x2) @x0)))
    :pattern ((ApplyTT (Tm_abs_7254e4b5321392f7c8fab7959b815051 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_7254e4b5321392f7c8fab7959b815051))
  :named interpretation_Tm_abs_7254e4b5321392f7c8fab7959b815051))
; z: a -> _: squash (r b z) -> Prims.GTot Type
(declare-fun Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3 (Term Universe) Term)
; kinding_Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-78,25)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3 @x0 @u1) (Tm_type (U_succ @u1)))
    :pattern ((HasType (Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3 @x0 @u1) (Tm_type (U_succ @u1))))
    :qid kinding_Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3))
  :named kinding_Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-78,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3 @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3 @x2 @u3)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3))
; interpretation_Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-78,25)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3 @x1 @u2))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-78,25)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
          (HasType
           @x4
           (Prims.squash (ApplyTT (ApplyTT x_1e9e5f472bd3045e3f889b0e41821f17_2 @x1) @x3))))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) (Tm_type @u2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(73,25-78,25)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3 @x1 @u2)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3))
(declare-fun Tm_abs_1c78380ca9c24cf027dd0193edf41f86 (Term Universe Term) Term)
; typing_Tm_abs_1c78380ca9c24cf027dd0193edf41f86
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,40-71,54); use=FStar.ReflexiveTransitiveClosure.fst(78,10-78,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_1c78380ca9c24cf027dd0193edf41f86 @x0 @u1 @x2)
     (Tm_arrow_b60b92fb6578a1e891d2847a1fa9f2f3 @x0 @u1))
    :pattern ((Tm_abs_1c78380ca9c24cf027dd0193edf41f86 @x0 @u1 @x2))
    :qid typing_Tm_abs_1c78380ca9c24cf027dd0193edf41f86))
  :named typing_Tm_abs_1c78380ca9c24cf027dd0193edf41f86))
; interpretation_Tm_abs_1c78380ca9c24cf027dd0193edf41f86
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,40-71,54); use=FStar.ReflexiveTransitiveClosure.fst(78,10-78,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_1c78380ca9c24cf027dd0193edf41f86 @x2 @u3 @x4) @x0) @x1)
     (FStar.ReflexiveTransitiveClosure._closure
      @u3
      x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
      x_1e9e5f472bd3045e3f889b0e41821f17_2
      @x0
      @x4))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_1c78380ca9c24cf027dd0193edf41f86 @x2 @u3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_1c78380ca9c24cf027dd0193edf41f86))
  :named interpretation_Tm_abs_1c78380ca9c24cf027dd0193edf41f86))































































































; Encoding query formula : forall (k:
;   Prims.pure_post (FStar.Pervasives.either (Prims.squash (x == y))
;         (z: a & _: Prims.squash (r x z) & FStar.ReflexiveTransitiveClosure._closure r z y))).
;   (forall (x:
;       FStar.Pervasives.either (Prims.squash (x == y))
;         (z: a & _: Prims.squash (r x z) & FStar.ReflexiveTransitiveClosure._closure r z y)).
;       {:pattern Prims.guard_free (k x)}
;       k x) ==>
;   (~(Refl? xy) /\ ~(Step? xy) /\ ~(Closure? xy) ==> Prims.l_False) /\
;   (forall (b: a). xy == FStar.ReflexiveTransitiveClosure.Refl b ==> x == y) /\
;   (~(Refl? xy) ==>
;     (forall (b: a) (b: a) (b: Prims.squash (r b b)).
;         xy == FStar.ReflexiveTransitiveClosure.Step b b b ==> r b b ==> r x y) /\
;     (~(Step? xy) ==>
;       (forall (b: a)
;           (b: a)
;           (b: a)
;           (b: FStar.ReflexiveTransitiveClosure._closure r b b)
;           (b: FStar.ReflexiveTransitiveClosure._closure r b b).
;           xy == FStar.ReflexiveTransitiveClosure.Closure b b b b b ==>
;           b << xy /\
;           (forall (any_result: FStar.ReflexiveTransitiveClosure._closure r b b).
;               b == any_result ==>
;               (forall (any_result:
;                   FStar.Pervasives.either (Prims.squash (b == b))
;                     (z: a &
;                       _: Prims.squash (r b z) &
;                       FStar.ReflexiveTransitiveClosure._closure r z b)).
;                   FStar.ReflexiveTransitiveClosure.closure_one_aux r b b b == any_result ==>
;                   (forall (k:
;                       Prims.pure_post (FStar.Pervasives.either (Prims.squash (x == y))
;                             (z: a &
;                               _: Prims.squash (r x z) &
;                               FStar.ReflexiveTransitiveClosure._closure r z y))).
;                       (forall (x:
;                           FStar.Pervasives.either (Prims.squash (x == y))
;                             (z: a &
;                               _: Prims.squash (r x z) &
;                               FStar.ReflexiveTransitiveClosure._closure r z y)).
;                           {:pattern Prims.guard_free (k x)}
;                           k x) ==>
;                       (~(Inl? (FStar.ReflexiveTransitiveClosure.closure_one_aux r b b b)) /\
;                         ~(Inr? (FStar.ReflexiveTransitiveClosure.closure_one_aux r b b b)) ==>
;                         Prims.l_False) /\
;                       (forall (b: Prims.squash (b == b)).
;                           FStar.ReflexiveTransitiveClosure.closure_one_aux r b b b ==
;                           FStar.Pervasives.Inl b ==>
;                           b == b /\ b << xy /\
;                           (forall (any_result: FStar.ReflexiveTransitiveClosure._closure r b b).
;                               b == any_result ==>
;                               (forall (any_result:
;                                   FStar.Pervasives.either (Prims.squash (b == b))
;                                     (z: a &
;                                       _: Prims.squash (r b z) &
;                                       FStar.ReflexiveTransitiveClosure._closure r z b)).
;                                   FStar.ReflexiveTransitiveClosure.closure_one_aux r b b b ==
;                                   any_result ==>
;                                   (forall (z: a) (x: Prims.unit). r b z <==> r x z) /\
;                                   (forall (z: a).
;                                       (forall (x: Prims.unit). r b z <==> r x z) /\
;                                       (forall (_: Prims.squash (r b z)). b == y)) /\
;                                   (forall (x: Prims.unit). b == b <==> x == y)))) /\
;                       (~(Inl? (FStar.ReflexiveTransitiveClosure.closure_one_aux r b b b)) ==>
;                         (forall (b: a)
;                             (b: Prims.squash (r b b))
;                             (b: FStar.ReflexiveTransitiveClosure._closure r b b).
;                             FStar.ReflexiveTransitiveClosure.closure_one_aux r b b b ==
;                             FStar.Pervasives.Inr (| b, b, b |) ==>
;                             (forall (b: FStar.ReflexiveTransitiveClosure._closure r b b).
;                                 b == b ==>
;                                 b << xy /\
;                                 (forall (any_result:
;                                     FStar.ReflexiveTransitiveClosure._closure r b b).
;                                     b == any_result ==>
;                                     (forall (any_result:
;                                         FStar.Pervasives.either (Prims.squash (b == b))
;                                           (z: a &
;                                             _: Prims.squash (r b z) &
;                                             FStar.ReflexiveTransitiveClosure._closure r z b)).
;                                         FStar.ReflexiveTransitiveClosure.closure_one_aux r b b b ==
;                                         any_result ==>
;                                         (forall (k:
;                                             Prims.pure_post (FStar.Pervasives.either (Prims.squash (x ==
;                                                         y))
;                                                   (z: a &
;                                                     _: Prims.squash (r x z) &
;                                                     FStar.ReflexiveTransitiveClosure._closure r z y)
;                                               )).
;                                             (forall (x:
;                                                 FStar.Pervasives.either (Prims.squash (x == y))
;                                                   (z: a &
;                                                     _: Prims.squash (r x z) &
;                                                     FStar.ReflexiveTransitiveClosure._closure r z y))
;                                               .
;                                                 {:pattern Prims.guard_free (k x)}
;                                                 k x) ==>
;                                             (~(Inl? (FStar.ReflexiveTransitiveClosure.closure_one_aux
;                                                       r
;                                                       b
;                                                       b
;                                                       b)) /\
;                                               ~(Inr? (FStar.ReflexiveTransitiveClosure.closure_one_aux
;                                                       r
;                                                       b
;                                                       b
;                                                       b)) ==>
;                                               Prims.l_False) /\
;                                             (forall (b: Prims.squash (b == b)).
;                                                 FStar.ReflexiveTransitiveClosure.closure_one_aux r
;                                                   b
;                                                   b
;                                                   b ==
;                                                 FStar.Pervasives.Inl b ==>
;                                                 (r b b ==> r x b) /\
;                                                 (forall (any_result: Prims.squash (r b b)). b == y)) /\
;                                             (~(Inl? (FStar.ReflexiveTransitiveClosure.closure_one_aux
;                                                       r
;                                                       b
;                                                       b
;                                                       b)) ==>
;                                               (forall (b: a)
;                                                   (b: Prims.squash (r b b))
;                                                   (b:
;                                                   FStar.ReflexiveTransitiveClosure._closure r b b).
;                                                   FStar.ReflexiveTransitiveClosure.closure_one_aux r
;                                                     b
;                                                     b
;                                                     b ==
;                                                   FStar.Pervasives.Inr (| b, b, b |) ==>
;                                                   (forall (b: Prims.squash (r b b))
;                                                       (any_result:
;                                                       FStar.ReflexiveTransitiveClosure._closure r
;                                                         b
;                                                         b).
;                                                       FStar.ReflexiveTransitiveClosure.Step b b b ==
;                                                       any_result ==>
;                                                       (forall (b:
;                                                           FStar.ReflexiveTransitiveClosure._closure
;                                                             r b b).
;                                                           FStar.ReflexiveTransitiveClosure.Closure b
;                                                             b
;                                                             b
;                                                             any_result
;                                                             b ==
;                                                           b ==>
;                                                           (forall (b:
;                                                               FStar.ReflexiveTransitiveClosure._closure
;                                                                 r b b).
;                                                               FStar.ReflexiveTransitiveClosure.Closure
;                                                                 b b b b b ==
;                                                               b ==>
;                                                               (r b b ==> r x b) /\
;                                                               (forall (any_result:
;                                                                   Prims.squash (r b b)).
;                                                                   b == y))))))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec closure_one_aux’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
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
        (Prims.pure_post
         uu___1647
         (FStar.Pervasives.either
          U_zero
          uu___1647
          (Tm_refine_d7efad9dbc8be445d09136690944caea uu___1647)
          (FStar.Pervasives.dtuple3
           uu___1647
           U_zero
           uu___1647
           x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
           (Tm_abs_377c5644528cbf5d2c1be785cc11de30 uu___1647)
           (Tm_abs_4b4509a971071f7c60c66534e552efb2 uu___1647)))))
       ;; def=Prims.fst(368,29-368,90); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
      (and
       (implies
        ;; def=FStar.ReflexiveTransitiveClosure.fst(73,33-73,35); use=FStar.ReflexiveTransitiveClosure.fst(74,8-74,10)
        (and
         ;; def=FStar.ReflexiveTransitiveClosure.fst(73,33-73,35); use=FStar.ReflexiveTransitiveClosure.fst(74,8-74,10)
         (not
          ;; def=FStar.ReflexiveTransitiveClosure.fst(73,33-73,35); use=FStar.ReflexiveTransitiveClosure.fst(74,8-74,10)
          (BoxBool_proj_0
           (FStar.ReflexiveTransitiveClosure.uu___is_Refl
            uu___1647
            x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
            x_1e9e5f472bd3045e3f889b0e41821f17_2
            x_7b3175a338288b12ab47b5ee7b9de14c_3
            x_7b3175a338288b12ab47b5ee7b9de14c_4
            x_99ece6c61cedb9b912dbc44c80a138ab_5)))
         ;; def=FStar.ReflexiveTransitiveClosure.fst(73,33-73,35); use=FStar.ReflexiveTransitiveClosure.fst(74,8-74,10)
         (not
          ;; def=FStar.ReflexiveTransitiveClosure.fst(73,33-73,35); use=FStar.ReflexiveTransitiveClosure.fst(74,8-74,10)
          (BoxBool_proj_0
           (FStar.ReflexiveTransitiveClosure.uu___is_Step
            uu___1647
            x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
            x_1e9e5f472bd3045e3f889b0e41821f17_2
            x_7b3175a338288b12ab47b5ee7b9de14c_3
            x_7b3175a338288b12ab47b5ee7b9de14c_4
            x_99ece6c61cedb9b912dbc44c80a138ab_5)))
         ;; def=FStar.ReflexiveTransitiveClosure.fst(73,33-73,35); use=FStar.ReflexiveTransitiveClosure.fst(74,8-74,10)
         (not
          ;; def=FStar.ReflexiveTransitiveClosure.fst(73,33-73,35); use=FStar.ReflexiveTransitiveClosure.fst(74,8-74,10)
          (BoxBool_proj_0
           (FStar.ReflexiveTransitiveClosure.uu___is_Closure
            uu___1647
            x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
            x_1e9e5f472bd3045e3f889b0e41821f17_2
            x_7b3175a338288b12ab47b5ee7b9de14c_3
            x_7b3175a338288b12ab47b5ee7b9de14c_4
            x_99ece6c61cedb9b912dbc44c80a138ab_5))))
        label_1)
       ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
           ;; def=FStar.ReflexiveTransitiveClosure.fst(73,33-75,10); use=FStar.ReflexiveTransitiveClosure.fst(74,8-75,10)
           (=
            x_99ece6c61cedb9b912dbc44c80a138ab_5
            (FStar.ReflexiveTransitiveClosure.Refl
             uu___1647
             x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
             x_1e9e5f472bd3045e3f889b0e41821f17_2
             @x1)))
          ;; def=FStar.ReflexiveTransitiveClosure.fst(70,25-70,33); use=FStar.ReflexiveTransitiveClosure.fst(75,18-75,20)
          (or
           label_2
           ;; def=FStar.ReflexiveTransitiveClosure.fst(70,25-70,33); use=FStar.ReflexiveTransitiveClosure.fst(75,18-75,20)
           (= x_7b3175a338288b12ab47b5ee7b9de14c_3 x_7b3175a338288b12ab47b5ee7b9de14c_4)))
         :qid @query.2))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
        (not
         ;; def=FStar.ReflexiveTransitiveClosure.fst(73,33-73,35); use=FStar.ReflexiveTransitiveClosure.fst(74,8-74,10)
         (BoxBool_proj_0
          (FStar.ReflexiveTransitiveClosure.uu___is_Refl
           uu___1647
           x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
           x_1e9e5f472bd3045e3f889b0e41821f17_2
           x_7b3175a338288b12ab47b5ee7b9de14c_3
           x_7b3175a338288b12ab47b5ee7b9de14c_4
           x_99ece6c61cedb9b912dbc44c80a138ab_5)))
        ;; def=Prims.fst(355,2-355,39); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
        (and
         ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
         (forall ((@x1 Term))
          (! (implies
            (HasType @x1 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
            ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
               ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (Prims.squash (ApplyTT (ApplyTT x_1e9e5f472bd3045e3f889b0e41821f17_2 @x1) @x2)))
                   ;; def=FStar.ReflexiveTransitiveClosure.fst(73,33-76,15); use=FStar.ReflexiveTransitiveClosure.fst(74,8-76,15)
                   (=
                    x_99ece6c61cedb9b912dbc44c80a138ab_5
                    (FStar.ReflexiveTransitiveClosure.Step
                     uu___1647
                     x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                     x_1e9e5f472bd3045e3f889b0e41821f17_2
                     @x1
                     @x2
                     @x3))
                   ;; def=FStar.ReflexiveTransitiveClosure.fst(25,29-25,36); use=FStar.ReflexiveTransitiveClosure.fst(76,29-76,31)
                   (Valid
                    ;; def=FStar.ReflexiveTransitiveClosure.fst(25,29-25,36); use=FStar.ReflexiveTransitiveClosure.fst(76,29-76,31)
                    (ApplyTT (ApplyTT x_1e9e5f472bd3045e3f889b0e41821f17_2 @x1) @x2)))
                  ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(76,29-76,31)
                  (or
                   label_3
                   ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(76,29-76,31)
                   (Valid
                    ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(76,29-76,31)
                    (ApplyTT
                     (ApplyTT
                      x_1e9e5f472bd3045e3f889b0e41821f17_2
                      x_7b3175a338288b12ab47b5ee7b9de14c_3)
                     x_7b3175a338288b12ab47b5ee7b9de14c_4))))
                 :qid @query.5)))
              :qid @query.4)))
           :qid @query.3))
         (implies
          ;; def=Prims.fst(355,19-355,21); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
          (not
           ;; def=FStar.ReflexiveTransitiveClosure.fst(73,33-73,35); use=FStar.ReflexiveTransitiveClosure.fst(74,8-74,10)
           (BoxBool_proj_0
            (FStar.ReflexiveTransitiveClosure.uu___is_Step
             uu___1647
             x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
             x_1e9e5f472bd3045e3f889b0e41821f17_2
             x_7b3175a338288b12ab47b5ee7b9de14c_3
             x_7b3175a338288b12ab47b5ee7b9de14c_4
             x_99ece6c61cedb9b912dbc44c80a138ab_5)))
          ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
          (forall ((@x1 Term))
           (! (implies
             (HasType @x1 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
             ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
             (forall ((@x2 Term))
              (! (implies
                (HasType @x2 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
                ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
                   ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType
                       @x4
                       (FStar.ReflexiveTransitiveClosure._closure
                        uu___1647
                        x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                        x_1e9e5f472bd3045e3f889b0e41821f17_2
                        @x1
                        @x2))
                      ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType
                           @x5
                           (FStar.ReflexiveTransitiveClosure._closure
                            uu___1647
                            x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                            x_1e9e5f472bd3045e3f889b0e41821f17_2
                            @x2
                            @x3))
                          ;; def=FStar.ReflexiveTransitiveClosure.fst(73,33-77,23); use=FStar.ReflexiveTransitiveClosure.fst(74,8-77,23)
                          (=
                           x_99ece6c61cedb9b912dbc44c80a138ab_5
                           (FStar.ReflexiveTransitiveClosure.Closure
                            uu___1647
                            x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                            x_1e9e5f472bd3045e3f889b0e41821f17_2
                            @x1
                            @x2
                            @x3
                            @x4
                            @x5)))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                         (and
                          ;; def=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33); use=FStar.ReflexiveTransitiveClosure.fst(78,32-78,34)
                          (or
                           label_4
                           ;; def=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33); use=FStar.ReflexiveTransitiveClosure.fst(78,32-78,34)
                           (Valid
                            ;; def=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33); use=FStar.ReflexiveTransitiveClosure.fst(78,32-78,34)
                            (Prims.precedes
                             uu___1647
                             uu___1647
                             (FStar.ReflexiveTransitiveClosure._closure
                              uu___1647
                              x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                              x_1e9e5f472bd3045e3f889b0e41821f17_2
                              @x2
                              @x3)
                             (FStar.ReflexiveTransitiveClosure._closure
                              uu___1647
                              x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                              x_1e9e5f472bd3045e3f889b0e41821f17_2
                              x_7b3175a338288b12ab47b5ee7b9de14c_3
                              x_7b3175a338288b12ab47b5ee7b9de14c_4)
                             @x5
                             x_99ece6c61cedb9b912dbc44c80a138ab_5)))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType
                               @x6
                               (FStar.ReflexiveTransitiveClosure._closure
                                uu___1647
                                x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                x_1e9e5f472bd3045e3f889b0e41821f17_2
                                @x2
                                @x3))
                              ;; def=FStar.ReflexiveTransitiveClosure.fst(69,5-77,23); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                              (= @x5 @x6))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x7
                                  (FStar.Pervasives.either
                                   U_zero
                                   uu___1647
                                   (Tm_refine_5aa920a17995d0f61a4f940906701385 uu___1647 @x2 @x3)
                                   (FStar.Pervasives.dtuple3
                                    uu___1647
                                    U_zero
                                    uu___1647
                                    x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                    (Tm_abs_7254e4b5321392f7c8fab7959b815051 uu___1647 @x2)
                                    (Tm_abs_1c78380ca9c24cf027dd0193edf41f86 @x2 uu___1647 @x3))))
                                 ;; def=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34); use=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34)
                                 (=
                                  (FStar.ReflexiveTransitiveClosure.closure_one_aux
                                   uu___1647
                                   x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                   x_1e9e5f472bd3045e3f889b0e41821f17_2
                                   @x2
                                   @x3
                                   @x5)
                                  @x7))
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x8
                                     (Prims.pure_post
                                      uu___1647
                                      (FStar.Pervasives.either
                                       U_zero
                                       uu___1647
                                       (Tm_refine_d7efad9dbc8be445d09136690944caea uu___1647)
                                       (FStar.Pervasives.dtuple3
                                        uu___1647
                                        U_zero
                                        uu___1647
                                        x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                        (Tm_abs_377c5644528cbf5d2c1be785cc11de30 uu___1647)
                                        (Tm_abs_4b4509a971071f7c60c66534e552efb2 uu___1647)))))
                                    ;; def=Prims.fst(368,29-368,90); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                    (forall ((@x9 Term))
                                     (! ;; def=Prims.fst(368,86-368,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                      (Valid
                                       ;; def=Prims.fst(368,86-368,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                       (ApplyTT @x8 @x9))
                                      :pattern ((ApplyTT @x8 @x9))
                                      :qid @query.14)))
                                   ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                   (and
                                    (implies
                                     ;; def=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34); use=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34)
                                     (and
                                      ;; def=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34); use=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34)
                                      (not
                                       ;; def=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34); use=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34)
                                       (BoxBool_proj_0
                                        (FStar.Pervasives.uu___is_Inl
                                         U_zero
                                         uu___1647
                                         (Tm_refine_5aa920a17995d0f61a4f940906701385
                                          uu___1647
                                          @x2
                                          @x3)
                                         (FStar.Pervasives.dtuple3
                                          uu___1647
                                          U_zero
                                          uu___1647
                                          x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                          (Tm_abs_7254e4b5321392f7c8fab7959b815051 uu___1647 @x2)
                                          (Tm_abs_1c78380ca9c24cf027dd0193edf41f86 @x2 uu___1647 @x3))
                                         (FStar.ReflexiveTransitiveClosure.closure_one_aux
                                          uu___1647
                                          x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                          x_1e9e5f472bd3045e3f889b0e41821f17_2
                                          @x2
                                          @x3
                                          @x5))))
                                      ;; def=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34); use=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34)
                                      (not
                                       ;; def=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34); use=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34)
                                       (BoxBool_proj_0
                                        (FStar.Pervasives.uu___is_Inr
                                         U_zero
                                         uu___1647
                                         (Tm_refine_5aa920a17995d0f61a4f940906701385
                                          uu___1647
                                          @x2
                                          @x3)
                                         (FStar.Pervasives.dtuple3
                                          uu___1647
                                          U_zero
                                          uu___1647
                                          x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                          (Tm_abs_7254e4b5321392f7c8fab7959b815051 uu___1647 @x2)
                                          (Tm_abs_1c78380ca9c24cf027dd0193edf41f86 @x2 uu___1647 @x3))
                                         (FStar.ReflexiveTransitiveClosure.closure_one_aux
                                          uu___1647
                                          x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                          x_1e9e5f472bd3045e3f889b0e41821f17_2
                                          @x2
                                          @x3
                                          @x5)))))
                                     label_5)
                                    ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType
                                         @x9
                                         (Tm_refine_5aa920a17995d0f61a4f940906701385
                                          uu___1647
                                          @x2
                                          @x3))
                                        ;; def=FStar.ReflexiveTransitiveClosure.fst(78,10-79,11); use=FStar.ReflexiveTransitiveClosure.fst(78,10-79,11)
                                        (=
                                         (FStar.ReflexiveTransitiveClosure.closure_one_aux
                                          uu___1647
                                          x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                          x_1e9e5f472bd3045e3f889b0e41821f17_2
                                          @x2
                                          @x3
                                          @x5)
                                         (FStar.Pervasives.Inl
                                          U_zero
                                          uu___1647
                                          (Tm_refine_5aa920a17995d0f61a4f940906701385
                                           uu___1647
                                           @x2
                                           @x3)
                                          (FStar.Pervasives.dtuple3
                                           uu___1647
                                           U_zero
                                           uu___1647
                                           x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                           (Tm_abs_7254e4b5321392f7c8fab7959b815051 uu___1647 @x2)
                                           (Tm_abs_1c78380ca9c24cf027dd0193edf41f86
                                            @x2
                                            uu___1647
                                            @x3))
                                          @x9)))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                       (and
                                        ;; def=FStar.ReflexiveTransitiveClosure.fst(77,14-77,17); use=FStar.ReflexiveTransitiveClosure.fst(79,37-79,39)
                                        (or
                                         label_6
                                         ;; def=FStar.ReflexiveTransitiveClosure.fst(77,14-77,17); use=FStar.ReflexiveTransitiveClosure.fst(79,37-79,39)
                                         (= @x2 @x3))
                                        ;; def=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33); use=FStar.ReflexiveTransitiveClosure.fst(79,37-79,39)
                                        (or
                                         label_7
                                         ;; def=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33); use=FStar.ReflexiveTransitiveClosure.fst(79,37-79,39)
                                         (Valid
                                          ;; def=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33); use=FStar.ReflexiveTransitiveClosure.fst(79,37-79,39)
                                          (Prims.precedes
                                           uu___1647
                                           uu___1647
                                           (FStar.ReflexiveTransitiveClosure._closure
                                            uu___1647
                                            x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                            x_1e9e5f472bd3045e3f889b0e41821f17_2
                                            @x1
                                            @x3)
                                           (FStar.ReflexiveTransitiveClosure._closure
                                            uu___1647
                                            x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                            x_1e9e5f472bd3045e3f889b0e41821f17_2
                                            x_7b3175a338288b12ab47b5ee7b9de14c_3
                                            x_7b3175a338288b12ab47b5ee7b9de14c_4)
                                           @x4
                                           x_99ece6c61cedb9b912dbc44c80a138ab_5)))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                        (forall ((@x10 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x10
                                             (FStar.ReflexiveTransitiveClosure._closure
                                              uu___1647
                                              x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                              x_1e9e5f472bd3045e3f889b0e41821f17_2
                                              @x1
                                              @x2))
                                            ;; def=FStar.ReflexiveTransitiveClosure.fst(69,5-77,20); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                            (= @x4 @x10))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x11
                                                (FStar.Pervasives.either
                                                 U_zero
                                                 uu___1647
                                                 (Tm_refine_5aa920a17995d0f61a4f940906701385
                                                  uu___1647
                                                  @x1
                                                  @x3)
                                                 (FStar.Pervasives.dtuple3
                                                  uu___1647
                                                  U_zero
                                                  uu___1647
                                                  x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                  (Tm_abs_7254e4b5321392f7c8fab7959b815051
                                                   uu___1647
                                                   @x1)
                                                  (Tm_abs_1c78380ca9c24cf027dd0193edf41f86
                                                   @x1
                                                   uu___1647
                                                   @x3))))
                                               ;; def=FStar.ReflexiveTransitiveClosure.fst(70,9-79,39); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                               (=
                                                (FStar.ReflexiveTransitiveClosure.closure_one_aux
                                                 uu___1647
                                                 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                 x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                 @x1
                                                 @x3
                                                 @x4)
                                                @x11))
                                              ;; def=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                              (and
                                               ;; def=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                               (forall ((@x12 Term) (@x13 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x12
                                                    x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
                                                   (HasType @x13 Prims.unit))
                                                  ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                  (or
                                                   label_8
                                                   ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                   (iff
                                                    ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,30)
                                                    (Valid
                                                     ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,30)
                                                     (ApplyTT
                                                      (ApplyTT
                                                       x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                       @x1)
                                                      @x12))
                                                    ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                    (Valid
                                                     ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                     (ApplyTT
                                                      (ApplyTT
                                                       x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                       x_7b3175a338288b12ab47b5ee7b9de14c_3)
                                                      @x12)))))
                                                 :qid @query.18))
                                               ;; def=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (HasType @x12 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
                                                  ;; def=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                  (and
                                                   ;; def=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                   (forall ((@x13 Term))
                                                    (! (implies
                                                      (HasType @x13 Prims.unit)
                                                      ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                      (or
                                                       label_9
                                                       ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                       (iff
                                                        ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,30)
                                                        (Valid
                                                         ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,30)
                                                         (ApplyTT
                                                          (ApplyTT
                                                           x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                           @x1)
                                                          @x12))
                                                        ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                        (Valid
                                                         ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                         (ApplyTT
                                                          (ApplyTT
                                                           x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                           x_7b3175a338288b12ab47b5ee7b9de14c_3)
                                                          @x12)))))
                                                     :qid @query.20))
                                                   ;; def=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                   (forall ((@x13 Term))
                                                    (! (implies
                                                      (HasType
                                                       @x13
                                                       (Prims.squash
                                                        (ApplyTT
                                                         (ApplyTT
                                                          x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                          @x1)
                                                         @x12)))
                                                      ;; def=FStar.ReflexiveTransitiveClosure.fst(73,31-77,17); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                      (or
                                                       label_10
                                                       ;; def=FStar.ReflexiveTransitiveClosure.fst(73,31-77,17); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                       (= @x3 x_7b3175a338288b12ab47b5ee7b9de14c_4)))
                                                     :qid @query.21))))
                                                 :qid @query.19))
                                               ;; def=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (HasType @x12 Prims.unit)
                                                  ;; def=FStar.ReflexiveTransitiveClosure.fst(70,25-70,33); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                  (or
                                                   label_11
                                                   ;; def=FStar.ReflexiveTransitiveClosure.fst(70,25-70,33); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                   (iff
                                                    ;; def=FStar.ReflexiveTransitiveClosure.fst(70,25-70,33); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,30)
                                                    (= @x1 @x3)
                                                    ;; def=FStar.ReflexiveTransitiveClosure.fst(70,25-70,33); use=FStar.ReflexiveTransitiveClosure.fst(79,15-79,39)
                                                    (=
                                                     x_7b3175a338288b12ab47b5ee7b9de14c_3
                                                     x_7b3175a338288b12ab47b5ee7b9de14c_4))))
                                                 :qid @query.22))))
                                             :qid @query.17)))
                                          :qid @query.16))))
                                      :qid @query.15))
                                    (implies
                                     ;; def=Prims.fst(355,19-355,21); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                     (not
                                      ;; def=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34); use=FStar.ReflexiveTransitiveClosure.fst(78,10-78,34)
                                      (BoxBool_proj_0
                                       (FStar.Pervasives.uu___is_Inl
                                        U_zero
                                        uu___1647
                                        (Tm_refine_5aa920a17995d0f61a4f940906701385
                                         uu___1647
                                         @x2
                                         @x3)
                                        (FStar.Pervasives.dtuple3
                                         uu___1647
                                         U_zero
                                         uu___1647
                                         x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                         (Tm_abs_7254e4b5321392f7c8fab7959b815051 uu___1647 @x2)
                                         (Tm_abs_1c78380ca9c24cf027dd0193edf41f86 @x2 uu___1647 @x3))
                                        (FStar.ReflexiveTransitiveClosure.closure_one_aux
                                         uu___1647
                                         x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                         x_1e9e5f472bd3045e3f889b0e41821f17_2
                                         @x2
                                         @x3
                                         @x5))))
                                     ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                     (forall ((@x9 Term))
                                      (! (implies
                                        (HasType @x9 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
                                        ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                        (forall ((@x10 Term))
                                         (! (implies
                                           (HasType
                                            @x10
                                            (Prims.squash
                                             (ApplyTT
                                              (ApplyTT x_1e9e5f472bd3045e3f889b0e41821f17_2 @x2)
                                              @x9)))
                                           ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x11
                                                (FStar.ReflexiveTransitiveClosure._closure
                                                 uu___1647
                                                 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                 x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                 @x9
                                                 @x3))
                                               ;; def=FStar.ReflexiveTransitiveClosure.fst(78,10-80,31); use=FStar.ReflexiveTransitiveClosure.fst(78,10-80,31)
                                               (=
                                                (FStar.ReflexiveTransitiveClosure.closure_one_aux
                                                 uu___1647
                                                 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                 x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                 @x2
                                                 @x3
                                                 @x5)
                                                (FStar.Pervasives.Inr
                                                 U_zero
                                                 uu___1647
                                                 (Tm_refine_5aa920a17995d0f61a4f940906701385
                                                  uu___1647
                                                  @x2
                                                  @x3)
                                                 (FStar.Pervasives.dtuple3
                                                  uu___1647
                                                  U_zero
                                                  uu___1647
                                                  x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                  (Tm_abs_7254e4b5321392f7c8fab7959b815051
                                                   uu___1647
                                                   @x2)
                                                  (Tm_abs_1c78380ca9c24cf027dd0193edf41f86
                                                   @x2
                                                   uu___1647
                                                   @x3))
                                                 (FStar.Pervasives.Mkdtuple3
                                                  uu___1647
                                                  U_zero
                                                  uu___1647
                                                  x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                  (Tm_abs_7254e4b5321392f7c8fab7959b815051
                                                   uu___1647
                                                   @x2)
                                                  (Tm_abs_1c78380ca9c24cf027dd0193edf41f86
                                                   @x2
                                                   uu___1647
                                                   @x3)
                                                  @x9
                                                  @x10
                                                  @x11))))
                                              ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                              (forall ((@x12 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x12
                                                   (FStar.ReflexiveTransitiveClosure._closure
                                                    uu___1647
                                                    x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                    x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                    @x9
                                                    @x3))
                                                  ;; def=FStar.ReflexiveTransitiveClosure.fst(80,23-81,15); use=FStar.ReflexiveTransitiveClosure.fst(81,10-81,40)
                                                  (= @x11 @x12))
                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                 (and
                                                  ;; def=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33); use=FStar.ReflexiveTransitiveClosure.fst(82,34-82,36)
                                                  (or
                                                   label_12
                                                   ;; def=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33); use=FStar.ReflexiveTransitiveClosure.fst(82,34-82,36)
                                                   (Valid
                                                    ;; def=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33); use=FStar.ReflexiveTransitiveClosure.fst(82,34-82,36)
                                                    (Prims.precedes
                                                     uu___1647
                                                     uu___1647
                                                     (FStar.ReflexiveTransitiveClosure._closure
                                                      uu___1647
                                                      x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                      x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                      @x1
                                                      @x2)
                                                     (FStar.ReflexiveTransitiveClosure._closure
                                                      uu___1647
                                                      x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                      x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                      x_7b3175a338288b12ab47b5ee7b9de14c_3
                                                      x_7b3175a338288b12ab47b5ee7b9de14c_4)
                                                     @x4
                                                     x_99ece6c61cedb9b912dbc44c80a138ab_5)))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                  (forall ((@x13 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x13
                                                       (FStar.ReflexiveTransitiveClosure._closure
                                                        uu___1647
                                                        x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                        x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                        @x1
                                                        @x2))
                                                      ;; def=FStar.ReflexiveTransitiveClosure.fst(69,5-77,20); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                      (= @x4 @x13))
                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                     (forall ((@x14 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType
                                                          @x14
                                                          (FStar.Pervasives.either
                                                           U_zero
                                                           uu___1647
                                                           (Tm_refine_5aa920a17995d0f61a4f940906701385
                                                            uu___1647
                                                            @x1
                                                            @x2)
                                                           (FStar.Pervasives.dtuple3
                                                            uu___1647
                                                            U_zero
                                                            uu___1647
                                                            x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                            (Tm_abs_7254e4b5321392f7c8fab7959b815051
                                                             uu___1647
                                                             @x1)
                                                            (Tm_abs_1c78380ca9c24cf027dd0193edf41f86
                                                             @x1
                                                             uu___1647
                                                             @x2))))
                                                         ;; def=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36); use=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36)
                                                         (=
                                                          (FStar.ReflexiveTransitiveClosure.closure_one_aux
                                                           uu___1647
                                                           x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                           x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                           @x1
                                                           @x2
                                                           @x4)
                                                          @x14))
                                                        (forall ((@x15 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType
                                                             @x15
                                                             (Prims.pure_post
                                                              uu___1647
                                                              (FStar.Pervasives.either
                                                               U_zero
                                                               uu___1647
                                                               (Tm_refine_d7efad9dbc8be445d09136690944caea
                                                                uu___1647)
                                                               (FStar.Pervasives.dtuple3
                                                                uu___1647
                                                                U_zero
                                                                uu___1647
                                                                x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                (Tm_abs_377c5644528cbf5d2c1be785cc11de30
                                                                 uu___1647)
                                                                (Tm_abs_4b4509a971071f7c60c66534e552efb2
                                                                 uu___1647)))))
                                                            ;; def=Prims.fst(368,29-368,90); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                            (forall ((@x16 Term))
                                                             (! ;; def=Prims.fst(368,86-368,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                              (Valid
                                                               ;; def=Prims.fst(368,86-368,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                               (ApplyTT @x15 @x16))
                                                              :pattern ((ApplyTT @x15 @x16))
                                                              :qid @query.30)))
                                                           ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                           (and
                                                            (implies
                                                             ;; def=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36); use=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36)
                                                             (and
                                                              ;; def=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36); use=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36)
                                                              (not
                                                               ;; def=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36); use=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36)
                                                               (BoxBool_proj_0
                                                                (FStar.Pervasives.uu___is_Inl
                                                                 U_zero
                                                                 uu___1647
                                                                 (Tm_refine_5aa920a17995d0f61a4f940906701385
                                                                  uu___1647
                                                                  @x1
                                                                  @x2)
                                                                 (FStar.Pervasives.dtuple3
                                                                  uu___1647
                                                                  U_zero
                                                                  uu___1647
                                                                  x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                  (Tm_abs_7254e4b5321392f7c8fab7959b815051
                                                                   uu___1647
                                                                   @x1)
                                                                  (Tm_abs_1c78380ca9c24cf027dd0193edf41f86
                                                                   @x1
                                                                   uu___1647
                                                                   @x2))
                                                                 (FStar.ReflexiveTransitiveClosure.closure_one_aux
                                                                  uu___1647
                                                                  x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                  x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                  @x1
                                                                  @x2
                                                                  @x4))))
                                                              ;; def=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36); use=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36)
                                                              (not
                                                               ;; def=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36); use=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36)
                                                               (BoxBool_proj_0
                                                                (FStar.Pervasives.uu___is_Inr
                                                                 U_zero
                                                                 uu___1647
                                                                 (Tm_refine_5aa920a17995d0f61a4f940906701385
                                                                  uu___1647
                                                                  @x1
                                                                  @x2)
                                                                 (FStar.Pervasives.dtuple3
                                                                  uu___1647
                                                                  U_zero
                                                                  uu___1647
                                                                  x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                  (Tm_abs_7254e4b5321392f7c8fab7959b815051
                                                                   uu___1647
                                                                   @x1)
                                                                  (Tm_abs_1c78380ca9c24cf027dd0193edf41f86
                                                                   @x1
                                                                   uu___1647
                                                                   @x2))
                                                                 (FStar.ReflexiveTransitiveClosure.closure_one_aux
                                                                  uu___1647
                                                                  x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                  x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                  @x1
                                                                  @x2
                                                                  @x4)))))
                                                             label_13)
                                                            ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                            (forall ((@x16 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType
                                                                 @x16
                                                                 (Tm_refine_5aa920a17995d0f61a4f940906701385
                                                                  uu___1647
                                                                  @x1
                                                                  @x2))
                                                                ;; def=FStar.ReflexiveTransitiveClosure.fst(82,12-83,13); use=FStar.ReflexiveTransitiveClosure.fst(82,12-83,13)
                                                                (=
                                                                 (FStar.ReflexiveTransitiveClosure.closure_one_aux
                                                                  uu___1647
                                                                  x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                  x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                  @x1
                                                                  @x2
                                                                  @x4)
                                                                 (FStar.Pervasives.Inl
                                                                  U_zero
                                                                  uu___1647
                                                                  (Tm_refine_5aa920a17995d0f61a4f940906701385
                                                                   uu___1647
                                                                   @x1
                                                                   @x2)
                                                                  (FStar.Pervasives.dtuple3
                                                                   uu___1647
                                                                   U_zero
                                                                   uu___1647
                                                                   x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                   (Tm_abs_7254e4b5321392f7c8fab7959b815051
                                                                    uu___1647
                                                                    @x1)
                                                                   (Tm_abs_1c78380ca9c24cf027dd0193edf41f86
                                                                    @x1
                                                                    uu___1647
                                                                    @x2))
                                                                  @x16)))
                                                               ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                               (and
                                                                (implies
                                                                 ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(83,27-83,32)
                                                                 (Valid
                                                                  ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(83,27-83,32)
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                    @x2)
                                                                   @x9))
                                                                 ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(83,27-83,32)
                                                                 (or
                                                                  label_14
                                                                  ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(83,27-83,32)
                                                                  (Valid
                                                                   ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(83,27-83,32)
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                     x_7b3175a338288b12ab47b5ee7b9de14c_3)
                                                                    @x9))))
                                                                ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                                (forall ((@x17 Term))
                                                                 (! (implies
                                                                   (HasType
                                                                    @x17
                                                                    (Prims.squash
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                       @x2)
                                                                      @x9)))
                                                                   ;; def=FStar.ReflexiveTransitiveClosure.fst(73,31-77,17); use=FStar.ReflexiveTransitiveClosure.fst(83,34-83,39)
                                                                   (or
                                                                    label_15
                                                                    ;; def=FStar.ReflexiveTransitiveClosure.fst(73,31-77,17); use=FStar.ReflexiveTransitiveClosure.fst(83,34-83,39)
                                                                    (=
                                                                     @x3
                                                                     x_7b3175a338288b12ab47b5ee7b9de14c_4)))
                                                                  :qid @query.32))))
                                                              :qid @query.31))
                                                            (implies
                                                             ;; def=Prims.fst(355,19-355,21); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                             (not
                                                              ;; def=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36); use=FStar.ReflexiveTransitiveClosure.fst(82,12-82,36)
                                                              (BoxBool_proj_0
                                                               (FStar.Pervasives.uu___is_Inl
                                                                U_zero
                                                                uu___1647
                                                                (Tm_refine_5aa920a17995d0f61a4f940906701385
                                                                 uu___1647
                                                                 @x1
                                                                 @x2)
                                                                (FStar.Pervasives.dtuple3
                                                                 uu___1647
                                                                 U_zero
                                                                 uu___1647
                                                                 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                 (Tm_abs_7254e4b5321392f7c8fab7959b815051
                                                                  uu___1647
                                                                  @x1)
                                                                 (Tm_abs_1c78380ca9c24cf027dd0193edf41f86
                                                                  @x1
                                                                  uu___1647
                                                                  @x2))
                                                                (FStar.ReflexiveTransitiveClosure.closure_one_aux
                                                                 uu___1647
                                                                 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                 x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                 @x1
                                                                 @x2
                                                                 @x4))))
                                                             ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                             (forall ((@x16 Term))
                                                              (! (implies
                                                                (HasType
                                                                 @x16
                                                                 x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1)
                                                                ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                                (forall ((@x17 Term))
                                                                 (! (implies
                                                                   (HasType
                                                                    @x17
                                                                    (Prims.squash
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                       @x1)
                                                                      @x16)))
                                                                   ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                                   (forall ((@x18 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType
                                                                        @x18
                                                                        (FStar.ReflexiveTransitiveClosure._closure
                                                                         uu___1647
                                                                         x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                         x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                         @x16
                                                                         @x2))
                                                                       ;; def=FStar.ReflexiveTransitiveClosure.fst(82,12-84,33); use=FStar.ReflexiveTransitiveClosure.fst(82,12-84,33)
                                                                       (=
                                                                        (FStar.ReflexiveTransitiveClosure.closure_one_aux
                                                                         uu___1647
                                                                         x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                         x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                         @x1
                                                                         @x2
                                                                         @x4)
                                                                        (FStar.Pervasives.Inr
                                                                         U_zero
                                                                         uu___1647
                                                                         (Tm_refine_5aa920a17995d0f61a4f940906701385
                                                                          uu___1647
                                                                          @x1
                                                                          @x2)
                                                                         (FStar.Pervasives.dtuple3
                                                                          uu___1647
                                                                          U_zero
                                                                          uu___1647
                                                                          x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                          (Tm_abs_7254e4b5321392f7c8fab7959b815051
                                                                           uu___1647
                                                                           @x1)
                                                                          (Tm_abs_1c78380ca9c24cf027dd0193edf41f86
                                                                           @x1
                                                                           uu___1647
                                                                           @x2))
                                                                         (FStar.Pervasives.Mkdtuple3
                                                                          uu___1647
                                                                          U_zero
                                                                          uu___1647
                                                                          x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                          (Tm_abs_7254e4b5321392f7c8fab7959b815051
                                                                           uu___1647
                                                                           @x1)
                                                                          (Tm_abs_1c78380ca9c24cf027dd0193edf41f86
                                                                           @x1
                                                                           uu___1647
                                                                           @x2)
                                                                          @x16
                                                                          @x17
                                                                          @x18))))
                                                                      ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                                      (forall ((@x19 Term))
                                                                       (! (implies
                                                                         (HasType
                                                                          @x19
                                                                          (Prims.squash
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                             @x2)
                                                                            @x9)))
                                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                                         (forall ((@x20 Term))
                                                                          (! (implies
                                                                            (and
                                                                             (HasType
                                                                              @x20
                                                                              (FStar.ReflexiveTransitiveClosure._closure
                                                                               uu___1647
                                                                               x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                               x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                               @x2
                                                                               @x9))
                                                                             ;; def=FStar.ReflexiveTransitiveClosure.fst(85,12-85,56); use=FStar.ReflexiveTransitiveClosure.fst(85,12-85,56)
                                                                             (=
                                                                              (FStar.ReflexiveTransitiveClosure.Step
                                                                               uu___1647
                                                                               x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                               x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                               @x2
                                                                               @x9
                                                                               @x10)
                                                                              @x20))
                                                                            ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                                            (forall ((@x21 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x21
                                                                                 (FStar.ReflexiveTransitiveClosure._closure
                                                                                  uu___1647
                                                                                  x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                                  x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                                  @x2
                                                                                  @x3))
                                                                                ;; def=FStar.ReflexiveTransitiveClosure.fst(86,12-86,61); use=FStar.ReflexiveTransitiveClosure.fst(86,12-86,61)
                                                                                (=
                                                                                 (FStar.ReflexiveTransitiveClosure.Closure
                                                                                  uu___1647
                                                                                  x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                                  x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                                  @x2
                                                                                  @x9
                                                                                  @x3
                                                                                  @x20
                                                                                  @x12)
                                                                                 @x21))
                                                                               ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                                               (forall ((@x22 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x22
                                                                                    (FStar.ReflexiveTransitiveClosure._closure
                                                                                     uu___1647
                                                                                     x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                                     x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                                     @x16
                                                                                     @x3))
                                                                                   ;; def=FStar.ReflexiveTransitiveClosure.fst(87,12-87,63); use=FStar.ReflexiveTransitiveClosure.fst(87,12-87,63)
                                                                                   (=
                                                                                    (FStar.ReflexiveTransitiveClosure.Closure
                                                                                     uu___1647
                                                                                     x_52118fc8ddc4a2d1b27e3d8d7c7afd77_1
                                                                                     x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                                     @x16
                                                                                     @x2
                                                                                     @x3
                                                                                     @x18
                                                                                     @x21)
                                                                                    @x22))
                                                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                                                  (and
                                                                                   (implies
                                                                                    ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(88,18-88,23)
                                                                                    (Valid
                                                                                     ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(88,18-88,23)
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                                       @x1)
                                                                                      @x16))
                                                                                    ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(88,18-88,23)
                                                                                    (or
                                                                                     label_16
                                                                                     ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(88,18-88,23)
                                                                                     (Valid
                                                                                      ;; def=FStar.ReflexiveTransitiveClosure.fst(71,30-71,37); use=FStar.ReflexiveTransitiveClosure.fst(88,18-88,23)
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                                        x_7b3175a338288b12ab47b5ee7b9de14c_3)
                                                                                       @x16))))
                                                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(74,2-88,33)
                                                                                   (forall
                                                                                     ((@x23 Term))
                                                                                    (! (implies
                                                                                      (HasType
                                                                                       @x23
                                                                                       (Prims.squash
                                                                                        (ApplyTT
                                                                                         (ApplyTT
                                                                                          x_1e9e5f472bd3045e3f889b0e41821f17_2
                                                                                          @x1)
                                                                                         @x16)))
                                                                                      ;; def=FStar.ReflexiveTransitiveClosure.fst(73,31-77,17); use=FStar.ReflexiveTransitiveClosure.fst(88,25-88,30)
                                                                                      (or
                                                                                       label_17
                                                                                       ;; def=FStar.ReflexiveTransitiveClosure.fst(73,31-77,17); use=FStar.ReflexiveTransitiveClosure.fst(88,25-88,30)
                                                                                       (=
                                                                                        @x3
                                                                                        x_7b3175a338288b12ab47b5ee7b9de14c_4)))
                                                                                     :qid @query.40))))
                                                                                 :qid @query.39)))
                                                                              :qid @query.38)))
                                                                           :qid @query.37)))
                                                                        :qid @query.36)))
                                                                     :qid @query.35)))
                                                                  :qid @query.34)))
                                                               :qid @query.33)))))
                                                          :qid @query.29)))
                                                       :qid @query.28)))
                                                    :qid @query.27))))
                                                :qid @query.26)))
                                             :qid @query.25)))
                                          :qid @query.24)))
                                       :qid @query.23)))))
                                  :qid @query.13)))
                               :qid @query.12)))
                            :qid @query.11))))
                        :qid @query.10)))
                     :qid @query.9)))
                  :qid @query.8)))
               :qid @query.7)))
            :qid @query.6)))))))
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
(echo "label_17")
(echo "label_16")
(echo "label_15")
(echo "label_14")
(echo "label_13")
(echo "label_12")
(echo "label_11")
(echo "label_10")
(echo "label_9")
(echo "label_8")
(echo "label_7")
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ReflexiveTransitiveClosure.closure_one_aux, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.ReflexiveTransitiveClosure.closure_one_aux
 (Universe Term Term Term Term Term)
 Term)
; Fuel-instrumented function name
(declare-fun
 FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented
 (Fuel Universe Term Term Term Term Term)
 Term)
(declare-fun Tm_abs_538cf35508bcc87d5abd0e303dc9b43c (Term Term Term Universe Term) Term)
(declare-fun Tm_abs_f8b4889e6297341f85c274ac221ea36c (Term Universe Term Term) Term)
; z: a -> Prims.GTot Type0
(declare-fun Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f (Term Universe) Term)
; z: a -> _: squash (r x z) -> Prims.GTot Type
(declare-fun Tm_arrow_7438855414b42c0cf44e171a2861a6de (Term Term Term Universe) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure_one_aux @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented
      MaxFuel
      @u0
      @x1
      @x2
      @x3
      @x4
      @x5))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure_one_aux @u0 @x1 @x2 @x3 @x4 @x5))
    :qid @fuel_correspondence_FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented))
  :named @fuel_correspondence_FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented
      (SFuel @u0)
      @u1
      @x2
      @x3
      @x4
      @x5
      @x6)
     (FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented
      ZFuel
      @u1
      @x2
      @x3
      @x4
      @x5
      @x6))
    :pattern
     ((FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented
       (SFuel @u0)
       @u1
       @x2
       @x3
       @x4
       @x5
       @x6))
    :qid @fuel_irrelevance_FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented))
  :named @fuel_irrelevance_FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_step; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_0a9cce6b953bcdf6fb175bb7ceb790d1))
  :named @kick_partial_app_0a9cce6b953bcdf6fb175bb7ceb790d1))
; interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,25-73,26); use=FStar.ReflexiveTransitiveClosure.fst(71,16-73,26)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x1 @u2))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(73,25-73,26); use=FStar.ReflexiveTransitiveClosure.fst(71,16-73,26)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x1 @u2)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
; interpretation_Tm_arrow_7438855414b42c0cf44e171a2861a6de
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(71,16-73,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7438855414b42c0cf44e171a2861a6de @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(71,16-73,26)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 (Prims.squash (ApplyTT (ApplyTT @x2 @x3) @x5))))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) (Tm_type @u4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_7438855414b42c0cf44e171a2861a6de.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(71,16-73,26)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_7438855414b42c0cf44e171a2861a6de.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7438855414b42c0cf44e171a2861a6de @x1 @x2 @x3 @u4)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_7438855414b42c0cf44e171a2861a6de))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_7438855414b42c0cf44e171a2861a6de))
; Equation for fuel-instrumented recursive function: FStar.ReflexiveTransitiveClosure.closure_one_aux
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
      (HasType @x4 @x2)
      (HasType @x5 @x2)
      (HasType @x6 (FStar.ReflexiveTransitiveClosure._closure @u1 @x2 @x3 @x4 @x5)))
     (=
      (FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented
       (SFuel @u0)
       @u1
       @x2
       @x3
       @x4
       @x5
       @x6)
      (let ((@lb7 @x6))
       (ite
        (is-FStar.ReflexiveTransitiveClosure.Refl @lb7)
        (FStar.Pervasives.Inl
         U_zero
         @u1
         (Tm_refine_5aa920a17995d0f61a4f940906701385 @u1 @x4 @x5)
         (FStar.Pervasives.dtuple3
          @u1
          U_zero
          @u1
          @x2
          (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x2 @u1 @x3 @x4)
          (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x2 @x3 @x4 @u1 @x5))
         Tm_unit)
        (ite
         (is-FStar.ReflexiveTransitiveClosure.Step @lb7)
         (FStar.Pervasives.Inr
          U_zero
          @u1
          (Tm_refine_5aa920a17995d0f61a4f940906701385 @u1 @x4 @x5)
          (FStar.Pervasives.dtuple3
           @u1
           U_zero
           @u1
           @x2
           (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x2 @u1 @x3 @x4)
           (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x2 @x3 @x4 @u1 @x5))
          (FStar.Pervasives.Mkdtuple3
           @u1
           U_zero
           @u1
           @x2
           (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x2 @u1 @x3 @x4)
           (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x2 @x3 @x4 @u1 @x5)
           @x5
           (FStar.ReflexiveTransitiveClosure.Step_@_2 @lb7)
           (FStar.ReflexiveTransitiveClosure.Refl @u1 @x2 @x3 @x5)))
         (ite
          (is-FStar.ReflexiveTransitiveClosure.Closure @lb7)
          (let
            ((@lb8
              (FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented
               @u0
               @u1
               @x2
               @x3
               (FStar.ReflexiveTransitiveClosure.Closure_@y @lb7)
               (FStar.ReflexiveTransitiveClosure.Closure_@z @lb7)
               (FStar.ReflexiveTransitiveClosure.Closure_@_4 @lb7))))
           (ite
            (is-FStar.Pervasives.Inl @lb8)
            (FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented
             @u0
             @u1
             @x2
             @x3
             (FStar.ReflexiveTransitiveClosure.Closure_@x @lb7)
             (FStar.ReflexiveTransitiveClosure.Closure_@z @lb7)
             (FStar.ReflexiveTransitiveClosure.Closure_@_3 @lb7))
            (ite
             (is-FStar.Pervasives.Inr @lb8)
             (let
               ((@lb9
                 (FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented
                  @u0
                  @u1
                  @x2
                  @x3
                  (FStar.ReflexiveTransitiveClosure.Closure_@x @lb7)
                  (FStar.ReflexiveTransitiveClosure.Closure_@y @lb7)
                  (FStar.ReflexiveTransitiveClosure.Closure_@_3 @lb7))))
              (ite
               (is-FStar.Pervasives.Inl @lb9)
               (FStar.Pervasives.Inr
                U_zero
                @u1
                (Tm_refine_5aa920a17995d0f61a4f940906701385 @u1 @x4 @x5)
                (FStar.Pervasives.dtuple3
                 @u1
                 U_zero
                 @u1
                 @x2
                 (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x2 @u1 @x3 @x4)
                 (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x2 @x3 @x4 @u1 @x5))
                (FStar.Pervasives.Mkdtuple3
                 @u1
                 U_zero
                 @u1
                 @x2
                 (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x2 @u1 @x3 @x4)
                 (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x2 @x3 @x4 @u1 @x5)
                 (FStar.Pervasives.Mkdtuple3_@_1 (FStar.Pervasives.Inr_@v @lb8))
                 (FStar.Pervasives.Mkdtuple3_@_2 (FStar.Pervasives.Inr_@v @lb8))
                 (FStar.Pervasives.Mkdtuple3_@_3 (FStar.Pervasives.Inr_@v @lb8))))
               (ite
                (is-FStar.Pervasives.Inr @lb9)
                (FStar.Pervasives.Inr
                 U_zero
                 @u1
                 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u1 @x4 @x5)
                 (FStar.Pervasives.dtuple3
                  @u1
                  U_zero
                  @u1
                  @x2
                  (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x2 @u1 @x3 @x4)
                  (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x2 @x3 @x4 @u1 @x5))
                 (FStar.Pervasives.Mkdtuple3
                  @u1
                  U_zero
                  @u1
                  @x2
                  (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x2 @u1 @x3 @x4)
                  (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x2 @x3 @x4 @u1 @x5)
                  (FStar.Pervasives.Mkdtuple3_@_1 (FStar.Pervasives.Inr_@v @lb9))
                  (FStar.Pervasives.Mkdtuple3_@_2 (FStar.Pervasives.Inr_@v @lb9))
                  (FStar.ReflexiveTransitiveClosure.Closure
                   @u1
                   @x2
                   @x3
                   (FStar.Pervasives.Mkdtuple3_@_1 (FStar.Pervasives.Inr_@v @lb9))
                   (FStar.ReflexiveTransitiveClosure.Closure_@y @lb7)
                   (FStar.ReflexiveTransitiveClosure.Closure_@z @lb7)
                   (FStar.Pervasives.Mkdtuple3_@_3 (FStar.Pervasives.Inr_@v @lb9))
                   (FStar.ReflexiveTransitiveClosure.Closure
                    @u1
                    @x2
                    @x3
                    (FStar.ReflexiveTransitiveClosure.Closure_@y @lb7)
                    (FStar.Pervasives.Mkdtuple3_@_1 (FStar.Pervasives.Inr_@v @lb8))
                    (FStar.ReflexiveTransitiveClosure.Closure_@z @lb7)
                    (FStar.ReflexiveTransitiveClosure.Step
                     @u1
                     @x2
                     @x3
                     (FStar.ReflexiveTransitiveClosure.Closure_@y @lb7)
                     (FStar.Pervasives.Mkdtuple3_@_1 (FStar.Pervasives.Inr_@v @lb8))
                     (FStar.Pervasives.Mkdtuple3_@_2 (FStar.Pervasives.Inr_@v @lb8)))
                    (FStar.Pervasives.Mkdtuple3_@_3 (FStar.Pervasives.Inr_@v @lb8))))))
                Tm_unit)))
             Tm_unit)))
          Tm_unit))))))
    :weight 0
    :pattern
     ((FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented
       (SFuel @u0)
       @u1
       @x2
       @x3
       @x4
       @x5
       @x6))
    :qid equation_with_fuel_FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented))
  :named equation_with_fuel_FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented))
; interpretation_Tm_abs_538cf35508bcc87d5abd0e303dc9b43c
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,40-71,54); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@x6 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x2 @x3 @x4 @u5 @x6) @x0) @x1)
     (FStar.ReflexiveTransitiveClosure._closure @u5 @x2 @x3 @x0 @x6))
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x2 @x3 @x4 @u5 @x6) @x0) @x1))
    :qid interpretation_Tm_abs_538cf35508bcc87d5abd0e303dc9b43c))
  :named interpretation_Tm_abs_538cf35508bcc87d5abd0e303dc9b43c))
; interpretation_Tm_abs_f8b4889e6297341f85c274ac221ea36c
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-71,37); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x1 @u2 @x3 @x4) @x0)
     (Prims.squash (ApplyTT (ApplyTT @x3 @x4) @x0)))
    :pattern ((ApplyTT (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_f8b4889e6297341f85c274ac221ea36c))
  :named interpretation_Tm_abs_f8b4889e6297341f85c274ac221ea36c))
; kinding_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,25-73,26); use=FStar.ReflexiveTransitiveClosure.fst(71,16-73,26)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x0 @u1)
     (Tm_type (U_max (U_succ U_zero) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x0 @u1)
       (Tm_type (U_max (U_succ U_zero) @u1))))
    :qid kinding_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
  :named kinding_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
; kinding_Tm_arrow_7438855414b42c0cf44e171a2861a6de
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-73,26); use=FStar.ReflexiveTransitiveClosure.fst(71,16-73,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_7438855414b42c0cf44e171a2861a6de @x0 @x1 @x2 @u3) (Tm_type (U_succ @u3)))
    :pattern
     ((HasType (Tm_arrow_7438855414b42c0cf44e171a2861a6de @x0 @x1 @x2 @u3) (Tm_type (U_succ @u3))))
    :qid kinding_Tm_arrow_7438855414b42c0cf44e171a2861a6de))
  :named kinding_Tm_arrow_7438855414b42c0cf44e171a2861a6de))
; Lemma: FStar.ReflexiveTransitiveClosure.closure_step
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_step; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x2 @x3 @x1)))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(55,20-55,33); use=FStar.ReflexiveTransitiveClosure.fst(64,4-64,16)
     (Valid
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(55,20-55,33); use=FStar.ReflexiveTransitiveClosure.fst(64,4-64,16)
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2) @x3)
       @x4)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2) @x3)
       @x4))
    :qid lemma_FStar.ReflexiveTransitiveClosure.closure_step))
  :named lemma_FStar.ReflexiveTransitiveClosure.closure_step))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
      (HasType @x4 @x2)
      (HasType @x5 @x2)
      (HasType @x6 (FStar.ReflexiveTransitiveClosure._closure @u1 @x2 @x3 @x4 @x5)))
     (HasType
      (FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented
       @u0
       @u1
       @x2
       @x3
       @x4
       @x5
       @x6)
      (FStar.Pervasives.either
       U_zero
       @u1
       (Tm_refine_5aa920a17995d0f61a4f940906701385 @u1 @x4 @x5)
       (FStar.Pervasives.dtuple3
        @u1
        U_zero
        @u1
        @x2
        (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x2 @u1 @x3 @x4)
        (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x2 @x3 @x4 @u1 @x5)))))
    :pattern
     ((FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented
       @u0
       @u1
       @x2
       @x3
       @x4
       @x5
       @x6))
    :qid token_correspondence_FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented))
  :named token_correspondence_FStar.ReflexiveTransitiveClosure.closure_one_aux.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x3 @x4)))
     (HasType
      (FStar.ReflexiveTransitiveClosure.closure_one_aux @u0 @x1 @x2 @x3 @x4 @x5)
      (FStar.Pervasives.either
       U_zero
       @u0
       (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x3 @x4)
       (FStar.Pervasives.dtuple3
        @u0
        U_zero
        @u0
        @x1
        (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x1 @u0 @x2 @x3)
        (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x1 @x2 @x3 @u0 @x4)))))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure_one_aux @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.ReflexiveTransitiveClosure.closure_one_aux))
  :named typing_FStar.ReflexiveTransitiveClosure.closure_one_aux))
; typing_Tm_abs_538cf35508bcc87d5abd0e303dc9b43c
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,40-71,54); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x0 @x1 @x2 @u3 @x4)
     (Tm_arrow_7438855414b42c0cf44e171a2861a6de @x0 @x1 @x2 @u3))
    :pattern ((Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x0 @x1 @x2 @u3 @x4))
    :qid typing_Tm_abs_538cf35508bcc87d5abd0e303dc9b43c))
  :named typing_Tm_abs_538cf35508bcc87d5abd0e303dc9b43c))
; typing_Tm_abs_f8b4889e6297341f85c274ac221ea36c
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(71,23-71,37); use=FStar.ReflexiveTransitiveClosure.fst(73,8-73,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x0 @u1 @x2 @x3)
     (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x0 @u1))
    :pattern ((Tm_abs_f8b4889e6297341f85c274ac221ea36c @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_f8b4889e6297341f85c274ac221ea36c))
  :named typing_Tm_abs_f8b4889e6297341f85c274ac221ea36c))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_a066686a500914fa91a34b63eba3c228))
  :named @kick_partial_app_a066686a500914fa91a34b63eba3c228))
(declare-fun Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4))
  :named refinement_kinding_Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
      (or
       ;; def=FStar.ReflexiveTransitiveClosure.fst(92,18-92,24); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
       (= @x3 @x4)
       ;; def=FStar.ReflexiveTransitiveClosure.fst(92,28-92,62); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
       (exists ((@x7 Term))
        (! (and
          (HasType @x7 @x5)
          ;; def=FStar.ReflexiveTransitiveClosure.fst(92,39-92,44); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fst(92,39-92,44); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
           (ApplyTT (ApplyTT @x6 @x3) @x7))
          ;; def=FStar.ReflexiveTransitiveClosure.fst(92,48-92,61); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fst(92,48-92,61); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u2) @x5) @x6)
             @x7)
            @x4)))
         :qid refinement_interpretation_Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4))
  :named refinement_interpretation_Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4))
; haseq for Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_c9cb1e48d392f93df32bab1c94bdcbf4))
  :named haseqTm_refine_c9cb1e48d392f93df32bab1c94bdcbf4))




































; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (x: a)
;   (y: a)
;   (xy: FStar.ReflexiveTransitiveClosure._closure r x y).
;   (* - Could not prove post-condition *)
;   forall (b:
;     FStar.Pervasives.either (Prims.squash (x == y))
;       (z: a & _: Prims.squash (r x z) & FStar.ReflexiveTransitiveClosure._closure r z y)).
;     FStar.ReflexiveTransitiveClosure.closure_one_aux r x y xy == b ==>
;     (forall (k:
;         Prims.pure_post (Prims.squash (x == y \/
;                 (exists (z: a). r x z /\ FStar.ReflexiveTransitiveClosure.closure r z y)))).
;         (forall (x:
;             Prims.squash (x == y \/
;                 (exists (z: a). r x z /\ FStar.ReflexiveTransitiveClosure.closure r z y))).
;             {:pattern Prims.guard_free (k x)}
;             k x) ==>
;         (~(Inl? b) /\ ~(Inr? b) ==> Prims.l_False) /\
;         (forall (b: Prims.squash (x == y)).
;             b == FStar.Pervasives.Inl b ==>
;             x == y \/ (exists (z: a). r x z /\ FStar.ReflexiveTransitiveClosure.closure r z y)) /\
;         (~(Inl? b) ==>
;           (forall (b: a)
;               (b: Prims.squash (r x b))
;               (b: FStar.ReflexiveTransitiveClosure._closure r b y).
;               b == FStar.Pervasives.Inr (| b, b, b |) ==>
;               r x b /\
;               (forall (pure_result: Prims.unit).
;                   r x b ==>
;                   (forall (b:
;                       Prims.squash (FStar.Nonempty.nonempty (FStar.ReflexiveTransitiveClosure._closure
;                                 r b y)))
;                       (any_result:
;                       Prims.squash (FStar.Nonempty.nonempty (FStar.ReflexiveTransitiveClosure._closure
;                                 r b y))).
;                       FStar.ReflexiveTransitiveClosure.closure r b y /\
;                       (forall (pure_result: Prims.unit).
;                           FStar.ReflexiveTransitiveClosure.closure r b y ==>
;                           x == y \/
;                           (exists (z: a). r x z /\ FStar.ReflexiveTransitiveClosure.closure r z y)))
;               ))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let closure_one_aux'’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType
           @x5
           (FStar.Pervasives.either
            U_zero
            a
            (Tm_refine_5aa920a17995d0f61a4f940906701385 a @x2 @x3)
            (FStar.Pervasives.dtuple3
             a
             U_zero
             a
             @x0
             (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x0 a @x1 @x2)
             (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x0 @x1 @x2 a @x3))))
          ;; def=FStar.ReflexiveTransitiveClosure.fst(93,8-93,36); use=FStar.ReflexiveTransitiveClosure.fst(93,8-93,36)
          (= (FStar.ReflexiveTransitiveClosure.closure_one_aux a @x0 @x1 @x2 @x3 @x4) @x5))
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType
              @x6
              (Prims.pure_post U_zero (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 a @x2 @x3 @x0 @x1)))
             ;; def=Prims.fst(368,29-368,90); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
             (forall ((@x7 Term))
              (! ;; def=Prims.fst(368,86-368,89); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
               (Valid
                ;; def=Prims.fst(368,86-368,89); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
                (ApplyTT @x6 @x7))
               :pattern ((ApplyTT @x6 @x7))
               :qid @query.3)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
            (and
             (implies
              ;; def=FStar.ReflexiveTransitiveClosure.fst(93,8-93,9); use=FStar.ReflexiveTransitiveClosure.fst(94,10-94,11)
              (and
               ;; def=FStar.ReflexiveTransitiveClosure.fst(93,8-93,9); use=FStar.ReflexiveTransitiveClosure.fst(94,10-94,11)
               (not
                ;; def=FStar.ReflexiveTransitiveClosure.fst(93,8-93,9); use=FStar.ReflexiveTransitiveClosure.fst(94,10-94,11)
                (BoxBool_proj_0
                 (FStar.Pervasives.uu___is_Inl
                  U_zero
                  a
                  (Tm_refine_5aa920a17995d0f61a4f940906701385 a @x2 @x3)
                  (FStar.Pervasives.dtuple3
                   a
                   U_zero
                   a
                   @x0
                   (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x0 a @x1 @x2)
                   (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x0 @x1 @x2 a @x3))
                  @x5)))
               ;; def=FStar.ReflexiveTransitiveClosure.fst(93,8-93,9); use=FStar.ReflexiveTransitiveClosure.fst(94,10-94,11)
               (not
                ;; def=FStar.ReflexiveTransitiveClosure.fst(93,8-93,9); use=FStar.ReflexiveTransitiveClosure.fst(94,10-94,11)
                (BoxBool_proj_0
                 (FStar.Pervasives.uu___is_Inr
                  U_zero
                  a
                  (Tm_refine_5aa920a17995d0f61a4f940906701385 a @x2 @x3)
                  (FStar.Pervasives.dtuple3
                   a
                   U_zero
                   a
                   @x0
                   (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x0 a @x1 @x2)
                   (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x0 @x1 @x2 a @x3))
                  @x5))))
              label_1)
             ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Tm_refine_5aa920a17995d0f61a4f940906701385 a @x2 @x3))
                 ;; def=FStar.ReflexiveTransitiveClosure.fst(93,8-95,11); use=FStar.ReflexiveTransitiveClosure.fst(94,10-95,11)
                 (=
                  @x5
                  (FStar.Pervasives.Inl
                   U_zero
                   a
                   (Tm_refine_5aa920a17995d0f61a4f940906701385 a @x2 @x3)
                   (FStar.Pervasives.dtuple3
                    a
                    U_zero
                    a
                    @x0
                    (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x0 a @x1 @x2)
                    (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x0 @x1 @x2 a @x3))
                   @x7)))
                ;; def=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63); use=FStar.ReflexiveTransitiveClosure.fst(95,15-95,17)
                (or
                 label_2
                 ;; def=FStar.ReflexiveTransitiveClosure.fst(92,18-92,24); use=FStar.ReflexiveTransitiveClosure.fst(95,15-95,17)
                 (= @x2 @x3)
                 ;; def=FStar.ReflexiveTransitiveClosure.fst(92,28-92,62); use=FStar.ReflexiveTransitiveClosure.fst(95,15-95,17)
                 (exists ((@x8 Term))
                  (! (and
                    (HasType @x8 @x0)
                    ;; def=FStar.ReflexiveTransitiveClosure.fst(92,39-92,44); use=FStar.ReflexiveTransitiveClosure.fst(95,15-95,17)
                    (Valid
                     ;; def=FStar.ReflexiveTransitiveClosure.fst(92,39-92,44); use=FStar.ReflexiveTransitiveClosure.fst(95,15-95,17)
                     (ApplyTT (ApplyTT @x1 @x2) @x8))
                    ;; def=FStar.ReflexiveTransitiveClosure.fst(92,48-92,61); use=FStar.ReflexiveTransitiveClosure.fst(95,15-95,17)
                    (Valid
                     ;; def=FStar.ReflexiveTransitiveClosure.fst(92,48-92,61); use=FStar.ReflexiveTransitiveClosure.fst(95,15-95,17)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok a) @x0) @x1)
                       @x8)
                      @x3)))
                   :qid @query.5))))
               :qid @query.4))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
              (not
               ;; def=FStar.ReflexiveTransitiveClosure.fst(93,8-93,9); use=FStar.ReflexiveTransitiveClosure.fst(94,10-94,11)
               (BoxBool_proj_0
                (FStar.Pervasives.uu___is_Inl
                 U_zero
                 a
                 (Tm_refine_5aa920a17995d0f61a4f940906701385 a @x2 @x3)
                 (FStar.Pervasives.dtuple3
                  a
                  U_zero
                  a
                  @x0
                  (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x0 a @x1 @x2)
                  (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x0 @x1 @x2 a @x3))
                 @x5)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
              (forall ((@x7 Term))
               (! (implies
                 (HasType @x7 @x0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
                 (forall ((@x8 Term))
                  (! (implies
                    (HasType @x8 (Prims.squash (ApplyTT (ApplyTT @x1 @x2) @x7)))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType @x9 (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x7 @x3))
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(93,8-96,29); use=FStar.ReflexiveTransitiveClosure.fst(94,10-96,29)
                        (=
                         @x5
                         (FStar.Pervasives.Inr
                          U_zero
                          a
                          (Tm_refine_5aa920a17995d0f61a4f940906701385 a @x2 @x3)
                          (FStar.Pervasives.dtuple3
                           a
                           U_zero
                           a
                           @x0
                           (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x0 a @x1 @x2)
                           (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x0 @x1 @x2 a @x3))
                          (FStar.Pervasives.Mkdtuple3
                           a
                           U_zero
                           a
                           @x0
                           (Tm_abs_f8b4889e6297341f85c274ac221ea36c @x0 a @x1 @x2)
                           (Tm_abs_538cf35508bcc87d5abd0e303dc9b43c @x0 @x1 @x2 a @x3)
                           @x7
                           @x8
                           @x9))))
                       ;; def=Prims.fst(409,29-409,97); use=FStar.ReflexiveTransitiveClosure.fst(97,6-97,12)
                       (and
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(97,13-97,18); use=FStar.ReflexiveTransitiveClosure.fst(97,6-97,12)
                        (or
                         label_3
                         ;; def=FStar.ReflexiveTransitiveClosure.fst(97,13-97,18); use=FStar.ReflexiveTransitiveClosure.fst(97,6-97,12)
                         (Valid
                          ;; def=FStar.ReflexiveTransitiveClosure.fst(97,13-97,18); use=FStar.ReflexiveTransitiveClosure.fst(97,6-97,12)
                          (ApplyTT (ApplyTT @x1 @x2) @x7)))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.ReflexiveTransitiveClosure.fst(97,6-97,12)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 Prims.unit)
                            ;; def=FStar.ReflexiveTransitiveClosure.fst(97,13-97,18); use=FStar.ReflexiveTransitiveClosure.fst(97,6-97,12)
                            (Valid
                             ;; def=FStar.ReflexiveTransitiveClosure.fst(97,13-97,18); use=FStar.ReflexiveTransitiveClosure.fst(97,6-97,12)
                             (ApplyTT (ApplyTT @x1 @x2) @x7)))
                           ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
                           (forall ((@x11 Term))
                            (! (implies
                              (HasType
                               @x11
                               (Prims.squash
                                (FStar.Nonempty.nonempty
                                 a
                                 (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x7 @x3))))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(93,3-100,8)
                              (forall ((@x12 Term))
                               (! (implies
                                 (HasType
                                  @x12
                                  (Prims.squash
                                   (FStar.Nonempty.nonempty
                                    a
                                    (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x7 @x3))))
                                 ;; def=Prims.fst(409,29-409,97); use=FStar.ReflexiveTransitiveClosure.fst(99,6-99,12)
                                 (and
                                  ;; def=FStar.ReflexiveTransitiveClosure.fst(99,13-99,28); use=FStar.ReflexiveTransitiveClosure.fst(99,6-99,12)
                                  (or
                                   label_4
                                   ;; def=FStar.ReflexiveTransitiveClosure.fst(99,13-99,28); use=FStar.ReflexiveTransitiveClosure.fst(99,6-99,12)
                                   (Valid
                                    ;; def=FStar.ReflexiveTransitiveClosure.fst(99,13-99,28); use=FStar.ReflexiveTransitiveClosure.fst(99,6-99,12)
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok a) @x0)
                                       @x1)
                                      @x7)
                                     @x3)))
                                  ;; def=Prims.fst(409,36-409,97); use=FStar.ReflexiveTransitiveClosure.fst(99,6-99,12)
                                  (forall ((@x13 Term))
                                   (! (implies
                                     (and
                                      (HasType @x13 Prims.unit)
                                      ;; def=FStar.ReflexiveTransitiveClosure.fst(99,13-99,28); use=FStar.ReflexiveTransitiveClosure.fst(99,6-99,12)
                                      (Valid
                                       ;; def=FStar.ReflexiveTransitiveClosure.fst(99,13-99,28); use=FStar.ReflexiveTransitiveClosure.fst(99,6-99,12)
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (FStar.ReflexiveTransitiveClosure.closure@tok a)
                                           @x0)
                                          @x1)
                                         @x7)
                                        @x3)))
                                     ;; def=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63); use=FStar.ReflexiveTransitiveClosure.fst(100,6-100,8)
                                     (or
                                      label_5
                                      ;; def=FStar.ReflexiveTransitiveClosure.fst(92,18-92,24); use=FStar.ReflexiveTransitiveClosure.fst(100,6-100,8)
                                      (= @x2 @x3)
                                      ;; def=FStar.ReflexiveTransitiveClosure.fst(92,28-92,62); use=FStar.ReflexiveTransitiveClosure.fst(100,6-100,8)
                                      (exists ((@x14 Term))
                                       (! (and
                                         (HasType @x14 @x0)
                                         ;; def=FStar.ReflexiveTransitiveClosure.fst(92,39-92,44); use=FStar.ReflexiveTransitiveClosure.fst(100,6-100,8)
                                         (Valid
                                          ;; def=FStar.ReflexiveTransitiveClosure.fst(92,39-92,44); use=FStar.ReflexiveTransitiveClosure.fst(100,6-100,8)
                                          (ApplyTT (ApplyTT @x1 @x2) @x14))
                                         ;; def=FStar.ReflexiveTransitiveClosure.fst(92,48-92,61); use=FStar.ReflexiveTransitiveClosure.fst(100,6-100,8)
                                         (Valid
                                          ;; def=FStar.ReflexiveTransitiveClosure.fst(92,48-92,61); use=FStar.ReflexiveTransitiveClosure.fst(100,6-100,8)
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (FStar.ReflexiveTransitiveClosure.closure@tok a)
                                              @x0)
                                             @x1)
                                            @x14)
                                           @x3)))
                                        :qid @query.13))))
                                    :qid @query.12))))
                                :qid @query.11)))
                             :qid @query.10)))
                          :qid @query.9))))
                      :qid @query.8)))
                   :qid @query.7)))
                :qid @query.6)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ReflexiveTransitiveClosure.closure_one_aux', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; kick_partial_app
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux'; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_a2dec4235c260b27ad22744b7cbdf049))
  :named @kick_partial_app_a2dec4235c260b27ad22744b7cbdf049))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_a066686a500914fa91a34b63eba3c228))
  :named @kick_partial_app_a066686a500914fa91a34b63eba3c228))
; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (x: a)
;   (y: a)
;   (xy: Prims.squash (FStar.ReflexiveTransitiveClosure.closure r x y)).
;   (* - Could not prove post-condition *)
;   FStar.Nonempty.nonempty (FStar.ReflexiveTransitiveClosure._closure r x y)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let closure_one’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType
        @x4
        (Prims.squash
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok a) @x0) @x1) @x2)
          @x3))))
      ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(106,2-106,18)
      (or
       label_1
       ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(106,2-106,18)
       (Valid
        ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(106,2-106,18)
        (FStar.Nonempty.nonempty a (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x2 @x3)))))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.closure_one, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 (Universe Term Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_4db5c32d5c43a32befee8e38191432df))
  :named @kick_partial_app_4db5c32d5c43a32befee8e38191432df))
; haseq for Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux'; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63); use=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_c9cb1e48d392f93df32bab1c94bdcbf4))
  :named haseqTm_refine_c9cb1e48d392f93df32bab1c94bdcbf4))
; refinement_interpretation
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux'; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63); use=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63); use=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63)
      (or
       ;; def=FStar.ReflexiveTransitiveClosure.fst(92,18-92,24); use=FStar.ReflexiveTransitiveClosure.fst(92,18-92,24)
       (= @x3 @x4)
       ;; def=FStar.ReflexiveTransitiveClosure.fst(92,28-92,62); use=FStar.ReflexiveTransitiveClosure.fst(92,28-92,62)
       (exists ((@x7 Term))
        (! (and
          (HasType @x7 @x5)
          ;; def=FStar.ReflexiveTransitiveClosure.fst(92,39-92,44); use=FStar.ReflexiveTransitiveClosure.fst(92,39-92,44)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fst(92,39-92,44); use=FStar.ReflexiveTransitiveClosure.fst(92,39-92,44)
           (ApplyTT (ApplyTT @x6 @x3) @x7))
          ;; def=FStar.ReflexiveTransitiveClosure.fst(92,48-92,61); use=FStar.ReflexiveTransitiveClosure.fst(92,48-92,61)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fst(92,48-92,61); use=FStar.ReflexiveTransitiveClosure.fst(92,48-92,61)
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u2) @x5) @x6)
             @x7)
            @x4)))
         :qid refinement_interpretation_Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4))
  :named refinement_interpretation_Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4))
; refinement kinding
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_one_aux'; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63); use=FStar.ReflexiveTransitiveClosure.fst(92,17-92,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4))
  :named refinement_kinding_Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_a066686a500914fa91a34b63eba3c228))
  :named @kick_partial_app_a066686a500914fa91a34b63eba3c228))






; Encoding query formula : forall (a: Type) (r: FStar.ReflexiveTransitiveClosure.binrel a) (x: a) (y: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.ReflexiveTransitiveClosure.closure r x y /\
;     (forall (pure_result: Prims.unit).
;         x == y \/ (exists (z: a). r x z /\ FStar.ReflexiveTransitiveClosure.closure r z y) ==>
;         p pure_result) ==>
;     FStar.ReflexiveTransitiveClosure.closure r x y /\
;     (forall (any_result: Prims.unit)
;         (any_result:
;         Prims.squash (x == y \/
;             (exists (z: a). r x z /\ FStar.ReflexiveTransitiveClosure.closure r z y)))
;         (any_result:
;         Prims.squash (x == y \/
;             (exists (z: a). r x z /\ FStar.ReflexiveTransitiveClosure.closure r z y))).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let closure_inversion’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(60,21-60,34); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fsti(60,21-60,34); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok a) @x0) @x1)
             @x2)
            @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.ReflexiveTransitiveClosure.fsti(61,20-61,64); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
              (or
               label_2
               ;; def=FStar.ReflexiveTransitiveClosure.fsti(61,20-61,26); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
               (= @x2 @x3)
               ;; def=FStar.ReflexiveTransitiveClosure.fsti(61,30-61,64); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
               (exists ((@x6 Term))
                (! (and
                  (HasType @x6 @x0)
                  ;; def=FStar.ReflexiveTransitiveClosure.fsti(61,41-61,46); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
                  (Valid
                   ;; def=FStar.ReflexiveTransitiveClosure.fsti(61,41-61,46); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
                   (ApplyTT (ApplyTT @x1 @x2) @x6))
                  ;; def=FStar.ReflexiveTransitiveClosure.fsti(61,50-61,63); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
                  (Valid
                   ;; def=FStar.ReflexiveTransitiveClosure.fsti(61,50-61,63); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok a) @x0) @x1)
                     @x6)
                    @x3)))
                 :qid @query.3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
         (and
          ;; def=FStar.ReflexiveTransitiveClosure.fst(103,15-103,30); use=FStar.ReflexiveTransitiveClosure.fst(108,51-108,53)
          (or
           label_3
           ;; def=FStar.ReflexiveTransitiveClosure.fst(103,15-103,30); use=FStar.ReflexiveTransitiveClosure.fst(108,51-108,53)
           (Valid
            ;; def=FStar.ReflexiveTransitiveClosure.fst(103,15-103,30); use=FStar.ReflexiveTransitiveClosure.fst(108,51-108,53)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok a) @x0) @x1)
              @x2)
             @x3)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 Prims.unit)
             ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
             (forall ((@x6 Term))
              (! (implies
                (HasType @x6 (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 a @x2 @x3 @x0 @x1))
                ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
                (forall ((@x7 Term))
                 (! (implies
                   (HasType @x7 (Tm_refine_c9cb1e48d392f93df32bab1c94bdcbf4 a @x2 @x3 @x0 @x1))
                   ;; def=Prims.fst(419,90-419,102); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.ReflexiveTransitiveClosure.fst(108,33-108,53)
                    (ApplyTT @x4 @x7)))
                  :qid @query.6)))
               :qid @query.5)))
            :qid @query.4))))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.closure_inversion, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___633 () Universe)
; a : Type (Type)
(declare-fun x_655ef7827eb4d80695787c2fbb4b427e_1 () Term)
; binder_x_655ef7827eb4d80695787c2fbb4b427e_1
;;; Fact-ids: 
(assert
 (! (HasType x_655ef7827eb4d80695787c2fbb4b427e_1 (Tm_type uu___633))
  :named binder_x_655ef7827eb4d80695787c2fbb4b427e_1))
; r : FStar.ReflexiveTransitiveClosure.binrel a (FStar.ReflexiveTransitiveClosure.binrel a)
(declare-fun x_fb7d26256a49701c9f1604b4ad3e1cad_2 () Term)
; binder_x_fb7d26256a49701c9f1604b4ad3e1cad_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_fb7d26256a49701c9f1604b4ad3e1cad_2
   (FStar.ReflexiveTransitiveClosure.binrel uu___633 x_655ef7827eb4d80695787c2fbb4b427e_1))
  :named binder_x_fb7d26256a49701c9f1604b4ad3e1cad_2))
; p : _: a -> Prims.prop (_: a -> Prims.prop)
(declare-fun x_60bfa1e2ea4883af3c79362a66cccfaf_3 () Term)
; _: a -> prop
(declare-fun Tm_arrow_eb8345352906a42c9c7cddde081d71ab (Universe) Term)
; kinding_Tm_arrow_eb8345352906a42c9c7cddde081d71ab
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(110,65-117,29); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,29)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_eb8345352906a42c9c7cddde081d71ab @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eb8345352906a42c9c7cddde081d71ab @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eb8345352906a42c9c7cddde081d71ab))
  :named kinding_Tm_arrow_eb8345352906a42c9c7cddde081d71ab))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(110,65-117,29); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,29)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_eb8345352906a42c9c7cddde081d71ab @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_eb8345352906a42c9c7cddde081d71ab @u2)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_eb8345352906a42c9c7cddde081d71ab))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_eb8345352906a42c9c7cddde081d71ab))
; interpretation_Tm_arrow_eb8345352906a42c9c7cddde081d71ab
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(110,65-117,29); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,29)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eb8345352906a42c9c7cddde081d71ab @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(110,65-117,29); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,29)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_655ef7827eb4d80695787c2fbb4b427e_1)
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_eb8345352906a42c9c7cddde081d71ab.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eb8345352906a42c9c7cddde081d71ab @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_eb8345352906a42c9c7cddde081d71ab))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_eb8345352906a42c9c7cddde081d71ab))
; binder_x_60bfa1e2ea4883af3c79362a66cccfaf_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_60bfa1e2ea4883af3c79362a66cccfaf_3
   (Tm_arrow_eb8345352906a42c9c7cddde081d71ab uu___633))
  :named binder_x_60bfa1e2ea4883af3c79362a66cccfaf_3))
; p_stable_on_r : Prims.squash (forall (x: a) (y: a). p x /\ r x y ==> p y) (Prims.squash (forall (x: a) (y: a). p x /\ r x y ==> p y))
(declare-fun x_3183633de9e58b3681fa7532ad6e439f_4 () Term)
(declare-fun Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(111,27-111,61); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd))
  :named refinement_kinding_Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(111,27-111,61); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(111,27-111,61); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 x_655ef7827eb4d80695787c2fbb4b427e_1)
          (HasType @x4 x_655ef7827eb4d80695787c2fbb4b427e_1)
          ;; def=FStar.ReflexiveTransitiveClosure.fst(111,40-111,43); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fst(111,40-111,43); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
           (ApplyTT x_60bfa1e2ea4883af3c79362a66cccfaf_3 @x3))
          ;; def=FStar.ReflexiveTransitiveClosure.fst(111,47-111,52); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fst(111,47-111,52); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
           (ApplyTT (ApplyTT x_fb7d26256a49701c9f1604b4ad3e1cad_2 @x3) @x4)))
         ;; def=FStar.ReflexiveTransitiveClosure.fst(111,57-111,60); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fst(111,57-111,60); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
          (ApplyTT x_60bfa1e2ea4883af3c79362a66cccfaf_3 @x4)))
        :qid refinement_interpretation_Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd @u2)))
    :qid refinement_interpretation_Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd))
  :named refinement_interpretation_Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd))
; haseq for Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(111,27-111,61); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd @u0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd @u0))))
    :qid haseqTm_refine_5ac4aa443d81f1213e188fa9e7e211bd))
  :named haseqTm_refine_5ac4aa443d81f1213e188fa9e7e211bd))
; binder_x_3183633de9e58b3681fa7532ad6e439f_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_3183633de9e58b3681fa7532ad6e439f_4
   (Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd uu___633))
  :named binder_x_3183633de9e58b3681fa7532ad6e439f_4))
; x : a (a)
(declare-fun x_e61a2fe68a0351efe8e1c7785c879c20_5 () Term)
; binder_x_e61a2fe68a0351efe8e1c7785c879c20_5
;;; Fact-ids: 
(assert
 (! (HasType x_e61a2fe68a0351efe8e1c7785c879c20_5 x_655ef7827eb4d80695787c2fbb4b427e_1)
  :named binder_x_e61a2fe68a0351efe8e1c7785c879c20_5))
; y : a (a)
(declare-fun x_e61a2fe68a0351efe8e1c7785c879c20_6 () Term)
; binder_x_e61a2fe68a0351efe8e1c7785c879c20_6
;;; Fact-ids: 
(assert
 (! (HasType x_e61a2fe68a0351efe8e1c7785c879c20_6 x_655ef7827eb4d80695787c2fbb4b427e_1)
  :named binder_x_e61a2fe68a0351efe8e1c7785c879c20_6))
; xy : FStar.ReflexiveTransitiveClosure._closure r x y (FStar.ReflexiveTransitiveClosure._closure r x y)
(declare-fun x_0e504dd5b22198660d251a14b442e37d_7 () Term)
; binder_x_0e504dd5b22198660d251a14b442e37d_7
;;; Fact-ids: 
(assert
 (! (HasType
   x_0e504dd5b22198660d251a14b442e37d_7
   (FStar.ReflexiveTransitiveClosure._closure
    uu___633
    x_655ef7827eb4d80695787c2fbb4b427e_1
    x_fb7d26256a49701c9f1604b4ad3e1cad_2
    x_e61a2fe68a0351efe8e1c7785c879c20_5
    x_e61a2fe68a0351efe8e1c7785c879c20_6))
  :named binder_x_0e504dd5b22198660d251a14b442e37d_7))
; px : Prims.squash (p x) (Prims.squash (p x))
(declare-fun x_4994d8dcdeda74099fc2ee32c23b2ff2_8 () Term)
; binder_x_4994d8dcdeda74099fc2ee32c23b2ff2_8
;;; Fact-ids: 
(assert
 (! (HasType
   x_4994d8dcdeda74099fc2ee32c23b2ff2_8
   (Prims.squash (ApplyTT x_60bfa1e2ea4883af3c79362a66cccfaf_3 x_e61a2fe68a0351efe8e1c7785c879c20_5)))
  :named binder_x_4994d8dcdeda74099fc2ee32c23b2ff2_8))

(declare-fun Tm_refine_182f745aa699210856f7f24f1d2a97ed (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(111,27-111,61); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_182f745aa699210856f7f24f1d2a97ed @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_182f745aa699210856f7f24f1d2a97ed @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_182f745aa699210856f7f24f1d2a97ed))
  :named refinement_kinding_Tm_refine_182f745aa699210856f7f24f1d2a97ed))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(111,27-111,61); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_182f745aa699210856f7f24f1d2a97ed @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(111,27-111,61); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 @x3)
          (HasType @x7 @x3)
          ;; def=FStar.ReflexiveTransitiveClosure.fst(111,40-111,43); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fst(111,40-111,43); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
           (ApplyTT @x4 @x6))
          ;; def=FStar.ReflexiveTransitiveClosure.fst(111,47-111,52); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fst(111,47-111,52); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
           (ApplyTT (ApplyTT @x5 @x6) @x7)))
         ;; def=FStar.ReflexiveTransitiveClosure.fst(111,57-111,60); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fst(111,57-111,60); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
          (ApplyTT @x4 @x7)))
        :qid refinement_interpretation_Tm_refine_182f745aa699210856f7f24f1d2a97ed.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_182f745aa699210856f7f24f1d2a97ed @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_182f745aa699210856f7f24f1d2a97ed))
  :named refinement_interpretation_Tm_refine_182f745aa699210856f7f24f1d2a97ed))
; haseq for Tm_refine_182f745aa699210856f7f24f1d2a97ed
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(111,27-111,61); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_182f745aa699210856f7f24f1d2a97ed @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_182f745aa699210856f7f24f1d2a97ed @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_182f745aa699210856f7f24f1d2a97ed))
  :named haseqTm_refine_182f745aa699210856f7f24f1d2a97ed))
(declare-fun
 Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4
 (Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(115,5-124,16); use=FStar.ReflexiveTransitiveClosure.fst(115,5-124,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4))
  :named refinement_kinding_Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(115,5-124,16); use=FStar.ReflexiveTransitiveClosure.fst(115,5-124,16)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 (Prims.squash (ApplyTT @x8 @x5)))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
       (Prims.precedes
        @u2
        @u2
        (FStar.ReflexiveTransitiveClosure._closure @u2 @x3 @x4 @x5 @x6)
        (FStar.ReflexiveTransitiveClosure._closure
         @u2
         x_655ef7827eb4d80695787c2fbb4b427e_1
         x_fb7d26256a49701c9f1604b4ad3e1cad_2
         x_e61a2fe68a0351efe8e1c7785c879c20_5
         x_e61a2fe68a0351efe8e1c7785c879c20_6)
        @x7
        x_0e504dd5b22198660d251a14b442e37d_7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4))
  :named refinement_interpretation_Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4))
; haseq for Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(115,5-124,16); use=FStar.ReflexiveTransitiveClosure.fst(115,5-124,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4 @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero (Prims.squash (ApplyTT @x6 @x3)))))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4 @u0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_48b0a90b80254c5c0ea98bc9759fe3f4))
  :named haseqTm_refine_48b0a90b80254c5c0ea98bc9759fe3f4))
(declare-fun
 FStar.ReflexiveTransitiveClosure._stable_on_closure
 (Universe Term Term Term Term Term Term Term Term)
 Term)



; r: binrel a ->     p: (_: a -> prop) ->     p_stable_on_r: squash (forall (x: a) (y: a). p x /\ r x y ==> p y) ->     x: a ->     y: a ->     xy: _closure r x y ->     px: squash (p x) {xy << xy}   -> GTot (squash (p y))
(declare-fun Tm_arrow_c444a9a0285cf058f5d699399215e2d1 (Universe) Term)
; kinding_Tm_arrow_c444a9a0285cf058f5d699399215e2d1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(110,25-124,16); use=FStar.ReflexiveTransitiveClosure.fst(110,60-124,16)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c444a9a0285cf058f5d699399215e2d1 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c444a9a0285cf058f5d699399215e2d1 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c444a9a0285cf058f5d699399215e2d1))
  :named kinding_Tm_arrow_c444a9a0285cf058f5d699399215e2d1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(110,25-124,16); use=FStar.ReflexiveTransitiveClosure.fst(110,60-124,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c444a9a0285cf058f5d699399215e2d1 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c444a9a0285cf058f5d699399215e2d1 @u2)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_c444a9a0285cf058f5d699399215e2d1))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_c444a9a0285cf058f5d699399215e2d1))
; interpretation_Tm_arrow_c444a9a0285cf058f5d699399215e2d1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(110,25-124,16); use=FStar.ReflexiveTransitiveClosure.fst(110,60-124,16)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c444a9a0285cf058f5d699399215e2d1 @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(110,25-124,16); use=FStar.ReflexiveTransitiveClosure.fst(110,60-124,16)
      (forall
        ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1))
          (HasType @x5 (Tm_refine_182f745aa699210856f7f24f1d2a97ed @u1 @x2 @x4 @x3))
          (HasType @x6 @x2)
          (HasType @x7 @x2)
          (HasType @x8 (FStar.ReflexiveTransitiveClosure._closure @u1 @x2 @x3 @x6 @x7))
          (HasType @x9 (Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4 @u1 @x2 @x3 @x6 @x7 @x8 @x4)))
         (HasType
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
            @x8)
           @x9)
          (Prims.squash (ApplyTT @x4 @x7))))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
            @x8)
           @x9))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_c444a9a0285cf058f5d699399215e2d1.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(110,25-124,16); use=FStar.ReflexiveTransitiveClosure.fst(110,60-124,16)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_c444a9a0285cf058f5d699399215e2d1.2))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(110,25-124,16); use=FStar.ReflexiveTransitiveClosure.fst(110,60-124,16)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_c444a9a0285cf058f5d699399215e2d1.3))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(110,25-124,16); use=FStar.ReflexiveTransitiveClosure.fst(110,60-124,16)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_c444a9a0285cf058f5d699399215e2d1.4))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(110,25-124,16); use=FStar.ReflexiveTransitiveClosure.fst(110,60-124,16)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1))
          (HasType @x5 (Tm_refine_182f745aa699210856f7f24f1d2a97ed @u1 @x2 @x4 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_c444a9a0285cf058f5d699399215e2d1.5))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(110,25-124,16); use=FStar.ReflexiveTransitiveClosure.fst(110,60-124,16)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1))
          (HasType @x5 (Tm_refine_182f745aa699210856f7f24f1d2a97ed @u1 @x2 @x4 @x3))
          (HasType @x6 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_c444a9a0285cf058f5d699399215e2d1.6))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(110,25-124,16); use=FStar.ReflexiveTransitiveClosure.fst(110,60-124,16)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1))
          (HasType @x5 (Tm_refine_182f745aa699210856f7f24f1d2a97ed @u1 @x2 @x4 @x3))
          (HasType @x6 @x2)
          (HasType @x7 @x2))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_c444a9a0285cf058f5d699399215e2d1.7))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(110,25-124,16); use=FStar.ReflexiveTransitiveClosure.fst(110,60-124,16)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2))
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1))
          (HasType @x5 (Tm_refine_182f745aa699210856f7f24f1d2a97ed @u1 @x2 @x4 @x3))
          (HasType @x6 @x2)
          (HasType @x7 @x2)
          (HasType @x8 (FStar.ReflexiveTransitiveClosure._closure @u1 @x2 @x3 @x6 @x7)))
         (IsTotFun
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
           @x8)))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
           @x8))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_c444a9a0285cf058f5d699399215e2d1.8))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c444a9a0285cf058f5d699399215e2d1 @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_c444a9a0285cf058f5d699399215e2d1))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_c444a9a0285cf058f5d699399215e2d1))
(declare-fun FStar.ReflexiveTransitiveClosure._stable_on_closure@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
  (forall ((@u0 Universe))
   (! ;; def=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
    (forall
      ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.ReflexiveTransitiveClosure._stable_on_closure@tok @u0) @x1)
              @x2)
             @x3)
            @x4)
           @x5)
          @x6)
         @x7)
        @x8)
       (FStar.ReflexiveTransitiveClosure._stable_on_closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.ReflexiveTransitiveClosure._stable_on_closure@tok @u0) @x1)
               @x2)
              @x3)
             @x4)
            @x5)
           @x6)
          @x7)
         @x8))
      :pattern
       ((FStar.ReflexiveTransitiveClosure._stable_on_closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
      :qid token_correspondence_FStar.ReflexiveTransitiveClosure._stable_on_closure.1))
    :pattern ((FStar.ReflexiveTransitiveClosure._stable_on_closure@tok @u0))
    :qid token_correspondence_FStar.ReflexiveTransitiveClosure._stable_on_closure))
  :named token_correspondence_FStar.ReflexiveTransitiveClosure._stable_on_closure))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.ReflexiveTransitiveClosure._stable_on_closure@tok @u0)
     (Tm_arrow_c444a9a0285cf058f5d699399215e2d1 @u0))
    :pattern ((FStar.ReflexiveTransitiveClosure._stable_on_closure@tok @u0))
    :qid function_token_typing_FStar.ReflexiveTransitiveClosure._stable_on_closure))
  :named function_token_typing_FStar.ReflexiveTransitiveClosure._stable_on_closure))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26); use=FStar.ReflexiveTransitiveClosure.fst(117,8-117,26)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
      (HasType @x4 (Tm_refine_182f745aa699210856f7f24f1d2a97ed @u0 @x1 @x3 @x2))
      (HasType @x5 @x1)
      (HasType @x6 @x1)
      (HasType @x7 (FStar.ReflexiveTransitiveClosure._closure @u0 @x1 @x2 @x5 @x6))
      (HasType @x8 (Tm_refine_48b0a90b80254c5c0ea98bc9759fe3f4 @u0 @x1 @x2 @x5 @x6 @x7 @x3)))
     (HasType
      (FStar.ReflexiveTransitiveClosure._stable_on_closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (Prims.squash (ApplyTT @x3 @x6))))
    :pattern
     ((FStar.ReflexiveTransitiveClosure._stable_on_closure @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_FStar.ReflexiveTransitiveClosure._stable_on_closure))
  :named typing_FStar.ReflexiveTransitiveClosure._stable_on_closure))
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_30dc287e1d60ec11efca70f8f483a1bd (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(115,5-124,16); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_30dc287e1d60ec11efca70f8f483a1bd @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_30dc287e1d60ec11efca70f8f483a1bd @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_30dc287e1d60ec11efca70f8f483a1bd))
  :named refinement_kinding_Tm_refine_30dc287e1d60ec11efca70f8f483a1bd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(115,5-124,16); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_30dc287e1d60ec11efca70f8f483a1bd @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Prims.squash (ApplyTT x_60bfa1e2ea4883af3c79362a66cccfaf_3 @x3)))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
       (Prims.precedes
        @u2
        @u2
        (FStar.ReflexiveTransitiveClosure._closure
         @u2
         x_655ef7827eb4d80695787c2fbb4b427e_1
         x_fb7d26256a49701c9f1604b4ad3e1cad_2
         @x3
         @x4)
        (FStar.ReflexiveTransitiveClosure._closure
         @u2
         x_655ef7827eb4d80695787c2fbb4b427e_1
         x_fb7d26256a49701c9f1604b4ad3e1cad_2
         x_e61a2fe68a0351efe8e1c7785c879c20_5
         x_e61a2fe68a0351efe8e1c7785c879c20_6)
        @x5
        x_0e504dd5b22198660d251a14b442e37d_7))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_30dc287e1d60ec11efca70f8f483a1bd @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_30dc287e1d60ec11efca70f8f483a1bd))
  :named refinement_interpretation_Tm_refine_30dc287e1d60ec11efca70f8f483a1bd))
; haseq for Tm_refine_30dc287e1d60ec11efca70f8f483a1bd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(115,5-124,16); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_30dc287e1d60ec11efca70f8f483a1bd @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (Prims.squash (ApplyTT x_60bfa1e2ea4883af3c79362a66cccfaf_3 @x1)))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_30dc287e1d60ec11efca70f8f483a1bd @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_30dc287e1d60ec11efca70f8f483a1bd))
  :named haseqTm_refine_30dc287e1d60ec11efca70f8f483a1bd))
; x: a -> y: a -> xy: _closure r x y -> px: squash (p x) {xy << xy} -> GTot (squash (p y))
(declare-fun Tm_arrow_152d70f98f2f361b961debc63e9cc0a3 (Universe) Term)
; kinding_Tm_arrow_152d70f98f2f361b961debc63e9cc0a3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(114,9-124,16); use=FStar.ReflexiveTransitiveClosure.fst(117,28-124,16)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_152d70f98f2f361b961debc63e9cc0a3 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_152d70f98f2f361b961debc63e9cc0a3 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_152d70f98f2f361b961debc63e9cc0a3))
  :named kinding_Tm_arrow_152d70f98f2f361b961debc63e9cc0a3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(114,9-124,16); use=FStar.ReflexiveTransitiveClosure.fst(117,28-124,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_152d70f98f2f361b961debc63e9cc0a3 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_152d70f98f2f361b961debc63e9cc0a3 @u2)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_152d70f98f2f361b961debc63e9cc0a3))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_152d70f98f2f361b961debc63e9cc0a3))
; interpretation_Tm_arrow_152d70f98f2f361b961debc63e9cc0a3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(114,9-124,16); use=FStar.ReflexiveTransitiveClosure.fst(117,28-124,16)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_152d70f98f2f361b961debc63e9cc0a3 @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(114,9-124,16); use=FStar.ReflexiveTransitiveClosure.fst(117,28-124,16)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 x_655ef7827eb4d80695787c2fbb4b427e_1)
          (HasType @x3 x_655ef7827eb4d80695787c2fbb4b427e_1)
          (HasType
           @x4
           (FStar.ReflexiveTransitiveClosure._closure
            @u1
            x_655ef7827eb4d80695787c2fbb4b427e_1
            x_fb7d26256a49701c9f1604b4ad3e1cad_2
            @x2
            @x3))
          (HasType @x5 (Tm_refine_30dc287e1d60ec11efca70f8f483a1bd @u1 @x2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (Prims.squash (ApplyTT x_60bfa1e2ea4883af3c79362a66cccfaf_3 @x3))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_152d70f98f2f361b961debc63e9cc0a3.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(114,9-124,16); use=FStar.ReflexiveTransitiveClosure.fst(117,28-124,16)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_655ef7827eb4d80695787c2fbb4b427e_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_152d70f98f2f361b961debc63e9cc0a3.2))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(114,9-124,16); use=FStar.ReflexiveTransitiveClosure.fst(117,28-124,16)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_655ef7827eb4d80695787c2fbb4b427e_1)
          (HasType @x3 x_655ef7827eb4d80695787c2fbb4b427e_1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_152d70f98f2f361b961debc63e9cc0a3.3))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(114,9-124,16); use=FStar.ReflexiveTransitiveClosure.fst(117,28-124,16)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 x_655ef7827eb4d80695787c2fbb4b427e_1)
          (HasType @x3 x_655ef7827eb4d80695787c2fbb4b427e_1)
          (HasType
           @x4
           (FStar.ReflexiveTransitiveClosure._closure
            @u1
            x_655ef7827eb4d80695787c2fbb4b427e_1
            x_fb7d26256a49701c9f1604b4ad3e1cad_2
            @x2
            @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_152d70f98f2f361b961debc63e9cc0a3.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_152d70f98f2f361b961debc63e9cc0a3 @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_152d70f98f2f361b961debc63e9cc0a3))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_152d70f98f2f361b961debc63e9cc0a3))
; Encoding query formula : forall (k: Prims.pure_post (Prims.squash (p y))).
;   (forall (x: Prims.squash (p y)). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Refl? xy) /\ ~(Step? xy) /\ ~(Closure? xy) ==> Prims.l_False) /\
;   (forall (b: a). xy == FStar.ReflexiveTransitiveClosure.Refl b ==> p y) /\
;   (~(Refl? xy) ==>
;     (forall (b: a) (b: a) (b: Prims.squash (r b b)).
;         xy == FStar.ReflexiveTransitiveClosure.Step b b b ==> p y) /\
;     (~(Step? xy) ==>
;       (forall (b: a)
;           (b: a)
;           (b: a)
;           (b: FStar.ReflexiveTransitiveClosure._closure r b b)
;           (b: FStar.ReflexiveTransitiveClosure._closure r b b).
;           xy == FStar.ReflexiveTransitiveClosure.Closure b b b b b ==>
;           (forall (b: Prims.squash (forall (x: a) (y: a). p x /\ r x y ==> p y))
;               (any_result:
;               (
;                     x: a ->
;                     y: a ->
;                     xy: FStar.ReflexiveTransitiveClosure._closure r x y ->
;                     px: Prims.squash (p x) {xy << xy}
;                   -> Prims.GTot (Prims.squash (p y)))).
;               (p x ==> p b) /\ b << xy /\
;               (forall (any_result: Prims.squash (p x)) (any_result: Prims.squash (p b)).
;                   b << xy /\
;                   (forall (any_result: Prims.squash (p b)) (any_result: Prims.squash (p b)).
;                       p b ==> p y))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec _stable_on_closure’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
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
        (Prims.pure_post
         U_zero
         (Prims.squash
          (ApplyTT x_60bfa1e2ea4883af3c79362a66cccfaf_3 x_e61a2fe68a0351efe8e1c7785c879c20_6))))
       ;; def=Prims.fst(368,29-368,90); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
      (and
       (implies
        ;; def=FStar.ReflexiveTransitiveClosure.fst(117,52-117,54); use=FStar.ReflexiveTransitiveClosure.fst(118,8-118,10)
        (and
         ;; def=FStar.ReflexiveTransitiveClosure.fst(117,52-117,54); use=FStar.ReflexiveTransitiveClosure.fst(118,8-118,10)
         (not
          ;; def=FStar.ReflexiveTransitiveClosure.fst(117,52-117,54); use=FStar.ReflexiveTransitiveClosure.fst(118,8-118,10)
          (BoxBool_proj_0
           (FStar.ReflexiveTransitiveClosure.uu___is_Refl
            uu___633
            x_655ef7827eb4d80695787c2fbb4b427e_1
            x_fb7d26256a49701c9f1604b4ad3e1cad_2
            x_e61a2fe68a0351efe8e1c7785c879c20_5
            x_e61a2fe68a0351efe8e1c7785c879c20_6
            x_0e504dd5b22198660d251a14b442e37d_7)))
         ;; def=FStar.ReflexiveTransitiveClosure.fst(117,52-117,54); use=FStar.ReflexiveTransitiveClosure.fst(118,8-118,10)
         (not
          ;; def=FStar.ReflexiveTransitiveClosure.fst(117,52-117,54); use=FStar.ReflexiveTransitiveClosure.fst(118,8-118,10)
          (BoxBool_proj_0
           (FStar.ReflexiveTransitiveClosure.uu___is_Step
            uu___633
            x_655ef7827eb4d80695787c2fbb4b427e_1
            x_fb7d26256a49701c9f1604b4ad3e1cad_2
            x_e61a2fe68a0351efe8e1c7785c879c20_5
            x_e61a2fe68a0351efe8e1c7785c879c20_6
            x_0e504dd5b22198660d251a14b442e37d_7)))
         ;; def=FStar.ReflexiveTransitiveClosure.fst(117,52-117,54); use=FStar.ReflexiveTransitiveClosure.fst(118,8-118,10)
         (not
          ;; def=FStar.ReflexiveTransitiveClosure.fst(117,52-117,54); use=FStar.ReflexiveTransitiveClosure.fst(118,8-118,10)
          (BoxBool_proj_0
           (FStar.ReflexiveTransitiveClosure.uu___is_Closure
            uu___633
            x_655ef7827eb4d80695787c2fbb4b427e_1
            x_fb7d26256a49701c9f1604b4ad3e1cad_2
            x_e61a2fe68a0351efe8e1c7785c879c20_5
            x_e61a2fe68a0351efe8e1c7785c879c20_6
            x_0e504dd5b22198660d251a14b442e37d_7))))
        label_1)
       ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 x_655ef7827eb4d80695787c2fbb4b427e_1)
           ;; def=FStar.ReflexiveTransitiveClosure.fst(117,52-119,10); use=FStar.ReflexiveTransitiveClosure.fst(118,8-119,10)
           (=
            x_0e504dd5b22198660d251a14b442e37d_7
            (FStar.ReflexiveTransitiveClosure.Refl
             uu___633
             x_655ef7827eb4d80695787c2fbb4b427e_1
             x_fb7d26256a49701c9f1604b4ad3e1cad_2
             @x1)))
          ;; def=FStar.ReflexiveTransitiveClosure.fst(116,18-116,23); use=FStar.ReflexiveTransitiveClosure.fst(119,14-119,16)
          (or
           label_2
           ;; def=FStar.ReflexiveTransitiveClosure.fst(116,18-116,23); use=FStar.ReflexiveTransitiveClosure.fst(119,14-119,16)
           (Valid
            ;; def=FStar.ReflexiveTransitiveClosure.fst(116,18-116,23); use=FStar.ReflexiveTransitiveClosure.fst(119,14-119,16)
            (ApplyTT x_60bfa1e2ea4883af3c79362a66cccfaf_3 x_e61a2fe68a0351efe8e1c7785c879c20_6))))
         :qid @query.2))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
        (not
         ;; def=FStar.ReflexiveTransitiveClosure.fst(117,52-117,54); use=FStar.ReflexiveTransitiveClosure.fst(118,8-118,10)
         (BoxBool_proj_0
          (FStar.ReflexiveTransitiveClosure.uu___is_Refl
           uu___633
           x_655ef7827eb4d80695787c2fbb4b427e_1
           x_fb7d26256a49701c9f1604b4ad3e1cad_2
           x_e61a2fe68a0351efe8e1c7785c879c20_5
           x_e61a2fe68a0351efe8e1c7785c879c20_6
           x_0e504dd5b22198660d251a14b442e37d_7)))
        ;; def=Prims.fst(355,2-355,39); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
        (and
         ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
         (forall ((@x1 Term))
          (! (implies
            (HasType @x1 x_655ef7827eb4d80695787c2fbb4b427e_1)
            ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_655ef7827eb4d80695787c2fbb4b427e_1)
               ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (Prims.squash (ApplyTT (ApplyTT x_fb7d26256a49701c9f1604b4ad3e1cad_2 @x1) @x2)))
                   ;; def=FStar.ReflexiveTransitiveClosure.fst(117,52-120,14); use=FStar.ReflexiveTransitiveClosure.fst(118,8-120,14)
                   (=
                    x_0e504dd5b22198660d251a14b442e37d_7
                    (FStar.ReflexiveTransitiveClosure.Step
                     uu___633
                     x_655ef7827eb4d80695787c2fbb4b427e_1
                     x_fb7d26256a49701c9f1604b4ad3e1cad_2
                     @x1
                     @x2
                     @x3)))
                  ;; def=FStar.ReflexiveTransitiveClosure.fst(116,18-116,23); use=FStar.ReflexiveTransitiveClosure.fst(120,18-120,20)
                  (or
                   label_3
                   ;; def=FStar.ReflexiveTransitiveClosure.fst(116,18-116,23); use=FStar.ReflexiveTransitiveClosure.fst(120,18-120,20)
                   (Valid
                    ;; def=FStar.ReflexiveTransitiveClosure.fst(116,18-116,23); use=FStar.ReflexiveTransitiveClosure.fst(120,18-120,20)
                    (ApplyTT
                     x_60bfa1e2ea4883af3c79362a66cccfaf_3
                     x_e61a2fe68a0351efe8e1c7785c879c20_6))))
                 :qid @query.5)))
              :qid @query.4)))
           :qid @query.3))
         (implies
          ;; def=Prims.fst(355,19-355,21); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
          (not
           ;; def=FStar.ReflexiveTransitiveClosure.fst(117,52-117,54); use=FStar.ReflexiveTransitiveClosure.fst(118,8-118,10)
           (BoxBool_proj_0
            (FStar.ReflexiveTransitiveClosure.uu___is_Step
             uu___633
             x_655ef7827eb4d80695787c2fbb4b427e_1
             x_fb7d26256a49701c9f1604b4ad3e1cad_2
             x_e61a2fe68a0351efe8e1c7785c879c20_5
             x_e61a2fe68a0351efe8e1c7785c879c20_6
             x_0e504dd5b22198660d251a14b442e37d_7)))
          ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
          (forall ((@x1 Term))
           (! (implies
             (HasType @x1 x_655ef7827eb4d80695787c2fbb4b427e_1)
             ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
             (forall ((@x2 Term))
              (! (implies
                (HasType @x2 x_655ef7827eb4d80695787c2fbb4b427e_1)
                ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 x_655ef7827eb4d80695787c2fbb4b427e_1)
                   ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType
                       @x4
                       (FStar.ReflexiveTransitiveClosure._closure
                        uu___633
                        x_655ef7827eb4d80695787c2fbb4b427e_1
                        x_fb7d26256a49701c9f1604b4ad3e1cad_2
                        @x1
                        @x2))
                      ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType
                           @x5
                           (FStar.ReflexiveTransitiveClosure._closure
                            uu___633
                            x_655ef7827eb4d80695787c2fbb4b427e_1
                            x_fb7d26256a49701c9f1604b4ad3e1cad_2
                            @x2
                            @x3))
                          ;; def=FStar.ReflexiveTransitiveClosure.fst(117,52-121,23); use=FStar.ReflexiveTransitiveClosure.fst(118,8-121,23)
                          (=
                           x_0e504dd5b22198660d251a14b442e37d_7
                           (FStar.ReflexiveTransitiveClosure.Closure
                            uu___633
                            x_655ef7827eb4d80695787c2fbb4b427e_1
                            x_fb7d26256a49701c9f1604b4ad3e1cad_2
                            @x1
                            @x2
                            @x3
                            @x4
                            @x5)))
                         ;; def=Prims.fst(381,28-381,49); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
                         (forall ((@x6 Term))
                          (! (implies
                            (HasType @x6 (Tm_refine_5ac4aa443d81f1213e188fa9e7e211bd uu___633))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
                            (forall ((@x7 Term))
                             (! (implies
                               (HasType @x7 (Tm_arrow_152d70f98f2f361b961debc63e9cc0a3 uu___633))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
                               (and
                                (implies
                                 ;; def=FStar.ReflexiveTransitiveClosure.fst(115,16-115,21); use=FStar.ReflexiveTransitiveClosure.fst(123,23-123,25)
                                 (Valid
                                  ;; def=FStar.ReflexiveTransitiveClosure.fst(115,16-115,21); use=FStar.ReflexiveTransitiveClosure.fst(123,23-123,25)
                                  (ApplyTT
                                   x_60bfa1e2ea4883af3c79362a66cccfaf_3
                                   x_e61a2fe68a0351efe8e1c7785c879c20_5))
                                 ;; def=FStar.ReflexiveTransitiveClosure.fst(115,16-115,21); use=FStar.ReflexiveTransitiveClosure.fst(123,23-123,25)
                                 (or
                                  label_4
                                  ;; def=FStar.ReflexiveTransitiveClosure.fst(115,16-115,21); use=FStar.ReflexiveTransitiveClosure.fst(123,23-123,25)
                                  (Valid
                                   ;; def=FStar.ReflexiveTransitiveClosure.fst(115,16-115,21); use=FStar.ReflexiveTransitiveClosure.fst(123,23-123,25)
                                   (ApplyTT x_60bfa1e2ea4883af3c79362a66cccfaf_3 @x1))))
                                ;; def=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16); use=FStar.ReflexiveTransitiveClosure.fst(123,23-123,25)
                                (or
                                 label_5
                                 ;; def=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16); use=FStar.ReflexiveTransitiveClosure.fst(123,23-123,25)
                                 (Valid
                                  ;; def=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16); use=FStar.ReflexiveTransitiveClosure.fst(123,23-123,25)
                                  (Prims.precedes
                                   uu___633
                                   uu___633
                                   (FStar.ReflexiveTransitiveClosure._closure
                                    uu___633
                                    x_655ef7827eb4d80695787c2fbb4b427e_1
                                    x_fb7d26256a49701c9f1604b4ad3e1cad_2
                                    @x1
                                    @x2)
                                   (FStar.ReflexiveTransitiveClosure._closure
                                    uu___633
                                    x_655ef7827eb4d80695787c2fbb4b427e_1
                                    x_fb7d26256a49701c9f1604b4ad3e1cad_2
                                    x_e61a2fe68a0351efe8e1c7785c879c20_5
                                    x_e61a2fe68a0351efe8e1c7785c879c20_6)
                                   @x4
                                   x_0e504dd5b22198660d251a14b442e37d_7)))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (HasType
                                    @x8
                                    (Prims.squash
                                     (ApplyTT
                                      x_60bfa1e2ea4883af3c79362a66cccfaf_3
                                      x_e61a2fe68a0351efe8e1c7785c879c20_5)))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (HasType
                                       @x9
                                       (Prims.squash
                                        (ApplyTT x_60bfa1e2ea4883af3c79362a66cccfaf_3 @x2)))
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
                                      (and
                                       ;; def=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16); use=FStar.ReflexiveTransitiveClosure.fst(124,14-124,16)
                                       (or
                                        label_6
                                        ;; def=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16); use=FStar.ReflexiveTransitiveClosure.fst(124,14-124,16)
                                        (Valid
                                         ;; def=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16); use=FStar.ReflexiveTransitiveClosure.fst(124,14-124,16)
                                         (Prims.precedes
                                          uu___633
                                          uu___633
                                          (FStar.ReflexiveTransitiveClosure._closure
                                           uu___633
                                           x_655ef7827eb4d80695787c2fbb4b427e_1
                                           x_fb7d26256a49701c9f1604b4ad3e1cad_2
                                           @x2
                                           @x3)
                                          (FStar.ReflexiveTransitiveClosure._closure
                                           uu___633
                                           x_655ef7827eb4d80695787c2fbb4b427e_1
                                           x_fb7d26256a49701c9f1604b4ad3e1cad_2
                                           x_e61a2fe68a0351efe8e1c7785c879c20_5
                                           x_e61a2fe68a0351efe8e1c7785c879c20_6)
                                          @x5
                                          x_0e504dd5b22198660d251a14b442e37d_7)))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (HasType
                                           @x10
                                           (Prims.squash
                                            (ApplyTT x_60bfa1e2ea4883af3c79362a66cccfaf_3 @x2)))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(118,2-124,16)
                                          (forall ((@x11 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x11
                                               (Prims.squash
                                                (ApplyTT x_60bfa1e2ea4883af3c79362a66cccfaf_3 @x3)))
                                              ;; def=FStar.ReflexiveTransitiveClosure.fst(116,18-116,23); use=FStar.ReflexiveTransitiveClosure.fst(124,4-124,6)
                                              (Valid
                                               ;; def=FStar.ReflexiveTransitiveClosure.fst(116,18-116,23); use=FStar.ReflexiveTransitiveClosure.fst(124,4-124,6)
                                               (ApplyTT x_60bfa1e2ea4883af3c79362a66cccfaf_3 @x3)))
                                             ;; def=FStar.ReflexiveTransitiveClosure.fst(116,18-116,23); use=FStar.ReflexiveTransitiveClosure.fst(124,4-124,16)
                                             (or
                                              label_7
                                              ;; def=FStar.ReflexiveTransitiveClosure.fst(116,18-116,23); use=FStar.ReflexiveTransitiveClosure.fst(124,4-124,16)
                                              (Valid
                                               ;; def=FStar.ReflexiveTransitiveClosure.fst(116,18-116,23); use=FStar.ReflexiveTransitiveClosure.fst(124,4-124,16)
                                               (ApplyTT
                                                x_60bfa1e2ea4883af3c79362a66cccfaf_3
                                                x_e61a2fe68a0351efe8e1c7785c879c20_6))))
                                            :qid @query.16)))
                                         :qid @query.15))))
                                     :qid @query.14)))
                                  :qid @query.13))))
                              :qid @query.12)))
                           :qid @query.11)))
                        :qid @query.10)))
                     :qid @query.9)))
                  :qid @query.8)))
               :qid @query.7)))
            :qid @query.6)))))))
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
(echo "label_7")
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ReflexiveTransitiveClosure._stable_on_closure, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_ce6ac83a19a70869be03a9757191b6c1 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(70,28-70,89); use=FStar.ReflexiveTransitiveClosure.fst(126,4-126,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_ce6ac83a19a70869be03a9757191b6c1 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_ce6ac83a19a70869be03a9757191b6c1 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ce6ac83a19a70869be03a9757191b6c1))
  :named refinement_kinding_Tm_refine_ce6ac83a19a70869be03a9757191b6c1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(70,28-70,89); use=FStar.ReflexiveTransitiveClosure.fst(126,4-126,21)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ce6ac83a19a70869be03a9757191b6c1 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(70,28-70,89); use=FStar.ReflexiveTransitiveClosure.fst(126,4-126,21)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 @x3)
          (HasType @x7 @x3)
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(70,66-70,69); use=FStar.ReflexiveTransitiveClosure.fst(126,4-126,21)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fsti(70,66-70,69); use=FStar.ReflexiveTransitiveClosure.fst(126,4-126,21)
           (ApplyTT @x4 @x6))
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(70,73-70,80); use=FStar.ReflexiveTransitiveClosure.fst(126,4-126,21)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fsti(70,73-70,80); use=FStar.ReflexiveTransitiveClosure.fst(126,4-126,21)
           (ApplyTT (ApplyTT @x5 @x6) @x7)))
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(70,85-70,88); use=FStar.ReflexiveTransitiveClosure.fst(126,4-126,21)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(70,85-70,88); use=FStar.ReflexiveTransitiveClosure.fst(126,4-126,21)
          (ApplyTT @x4 @x7)))
        :pattern ((ApplyTT @x4 @x7) (ApplyTT (ApplyTT @x5 @x6) @x7))
        :qid refinement_interpretation_Tm_refine_ce6ac83a19a70869be03a9757191b6c1.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ce6ac83a19a70869be03a9757191b6c1 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ce6ac83a19a70869be03a9757191b6c1))
  :named refinement_interpretation_Tm_refine_ce6ac83a19a70869be03a9757191b6c1))
; haseq for Tm_refine_ce6ac83a19a70869be03a9757191b6c1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(70,28-70,89); use=FStar.ReflexiveTransitiveClosure.fst(126,4-126,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ce6ac83a19a70869be03a9757191b6c1 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_ce6ac83a19a70869be03a9757191b6c1 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_ce6ac83a19a70869be03a9757191b6c1))
  :named haseqTm_refine_ce6ac83a19a70869be03a9757191b6c1))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_a066686a500914fa91a34b63eba3c228))
  :named @kick_partial_app_a066686a500914fa91a34b63eba3c228))
(declare-fun Tm_refine_dc17caa349303c89ad7d4fd48732da58 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(128,12-128,32); use=FStar.ReflexiveTransitiveClosure.fst(128,12-128,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_dc17caa349303c89ad7d4fd48732da58 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_dc17caa349303c89ad7d4fd48732da58 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dc17caa349303c89ad7d4fd48732da58))
  :named refinement_kinding_Tm_refine_dc17caa349303c89ad7d4fd48732da58))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(128,12-128,32); use=FStar.ReflexiveTransitiveClosure.fst(128,12-128,32)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dc17caa349303c89ad7d4fd48732da58 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(128,12-128,15); use=FStar.ReflexiveTransitiveClosure.fst(128,12-128,15)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(128,12-128,15); use=FStar.ReflexiveTransitiveClosure.fst(128,12-128,15)
       (ApplyTT @x3 @x4))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(128,19-128,32); use=FStar.ReflexiveTransitiveClosure.fst(128,19-128,32)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(128,19-128,32); use=FStar.ReflexiveTransitiveClosure.fst(128,19-128,32)
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u2) @x5) @x6) @x4)
        @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_dc17caa349303c89ad7d4fd48732da58 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_dc17caa349303c89ad7d4fd48732da58))
  :named refinement_interpretation_Tm_refine_dc17caa349303c89ad7d4fd48732da58))
; haseq for Tm_refine_dc17caa349303c89ad7d4fd48732da58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(128,12-128,32); use=FStar.ReflexiveTransitiveClosure.fst(128,12-128,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_dc17caa349303c89ad7d4fd48732da58 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_dc17caa349303c89ad7d4fd48732da58 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_dc17caa349303c89ad7d4fd48732da58))
  :named haseqTm_refine_dc17caa349303c89ad7d4fd48732da58))


(declare-fun Tm_refine_60513c366d301ad583eb425f15be3884 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_60513c366d301ad583eb425f15be3884 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_60513c366d301ad583eb425f15be3884 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_60513c366d301ad583eb425f15be3884))
  :named refinement_kinding_Tm_refine_60513c366d301ad583eb425f15be3884))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_60513c366d301ad583eb425f15be3884 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 @x3)
          ;; def=FStar.ReflexiveTransitiveClosure.fst(127,24-127,27); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fst(127,24-127,27); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
           (ApplyTT @x4 @x5))
          ;; def=FStar.ReflexiveTransitiveClosure.fst(127,31-127,44); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
          (Valid
           ;; def=FStar.ReflexiveTransitiveClosure.fst(127,31-127,44); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u2) @x3) @x6)
             @x5)
            @x7)))
         ;; def=FStar.ReflexiveTransitiveClosure.fst(127,49-127,52); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fst(127,49-127,52); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
          (ApplyTT @x4 @x7)))
        :qid refinement_interpretation_Tm_refine_60513c366d301ad583eb425f15be3884.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_60513c366d301ad583eb425f15be3884 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_60513c366d301ad583eb425f15be3884))
  :named refinement_interpretation_Tm_refine_60513c366d301ad583eb425f15be3884))
; haseq for Tm_refine_60513c366d301ad583eb425f15be3884
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_60513c366d301ad583eb425f15be3884 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_60513c366d301ad583eb425f15be3884 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_60513c366d301ad583eb425f15be3884))
  :named haseqTm_refine_60513c366d301ad583eb425f15be3884))
; x: a -> squash (forall (y: a). p x /\ closure r x y ==> p y)
(declare-fun Tm_arrow_17994909c8d25c812f4ca6983e556804 (Term Universe Term Term) Term)
; kinding_Tm_arrow_17994909c8d25c812f4ca6983e556804
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(126,23-126,24); use=FStar.ReflexiveTransitiveClosure.fst(126,23-129,69)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_17994909c8d25c812f4ca6983e556804 @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_17994909c8d25c812f4ca6983e556804 @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_17994909c8d25c812f4ca6983e556804))
  :named kinding_Tm_arrow_17994909c8d25c812f4ca6983e556804))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(126,23-126,24); use=FStar.ReflexiveTransitiveClosure.fst(126,23-129,69)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_17994909c8d25c812f4ca6983e556804 @x2 @u3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_17994909c8d25c812f4ca6983e556804 @x2 @u3 @x4 @x5)))
    :qid FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_17994909c8d25c812f4ca6983e556804))
  :named FStar.ReflexiveTransitiveClosure_pre_typing_Tm_arrow_17994909c8d25c812f4ca6983e556804))
; interpretation_Tm_arrow_17994909c8d25c812f4ca6983e556804
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(126,23-126,24); use=FStar.ReflexiveTransitiveClosure.fst(126,23-129,69)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_17994909c8d25c812f4ca6983e556804 @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(126,23-126,24); use=FStar.ReflexiveTransitiveClosure.fst(126,23-129,69)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (Tm_refine_60513c366d301ad583eb425f15be3884 @u2 @x1 @x3 @x5 @x4)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_17994909c8d25c812f4ca6983e556804.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_17994909c8d25c812f4ca6983e556804 @x1 @u2 @x3 @x4)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_17994909c8d25c812f4ca6983e556804))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_17994909c8d25c812f4ca6983e556804))

(declare-fun Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098))
  :named refinement_kinding_Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x3)
         ;; def=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 @x3)
             ;; def=FStar.ReflexiveTransitiveClosure.fst(127,24-127,27); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
             (Valid
              ;; def=FStar.ReflexiveTransitiveClosure.fst(127,24-127,27); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
              (ApplyTT @x4 @x6))
             ;; def=FStar.ReflexiveTransitiveClosure.fst(127,31-127,44); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
             (Valid
              ;; def=FStar.ReflexiveTransitiveClosure.fst(127,31-127,44); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
              (ApplyTT
               (ApplyTT
                (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u2) @x3) @x5)
                @x6)
               @x7)))
            ;; def=FStar.ReflexiveTransitiveClosure.fst(127,49-127,52); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
            (Valid
             ;; def=FStar.ReflexiveTransitiveClosure.fst(127,49-127,52); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
             (ApplyTT @x4 @x7)))
           :qid refinement_interpretation_Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098.2)))
        :qid refinement_interpretation_Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098))
  :named refinement_interpretation_Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098))
; haseq for Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098))
  :named haseqTm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098))




; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (p: (_: a -> Prims.prop))
;   (hr: Prims.squash (forall (x: a) (y: a). {:pattern p y; r x y} p x /\ r x y ==> p y)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (x: a) (y: a). {:pattern FStar.ReflexiveTransitiveClosure.closure r x y}
;             p x /\ FStar.ReflexiveTransitiveClosure.closure r x y ==> p y) ==>
;         p pure_result) ==>
;     (forall (x: a).
;         (* - Could not prove post-condition *)
;         forall (y: a).
;           (* - Could not prove post-condition *)
;           forall (_: Prims.squash (p x /\ FStar.ReflexiveTransitiveClosure.closure r x y)).
;             (* - Could not prove post-condition *)
;             (forall (x: a) (y: a). p x /\ r x y ==> p y) /\
;             (forall (any_result: Prims.unit).
;                 FStar.Nonempty.nonempty (FStar.ReflexiveTransitiveClosure._closure r x y) /\
;                 (forall (return_val: a: Type{FStar.Nonempty.nonempty a}).
;                     return_val == FStar.ReflexiveTransitiveClosure._closure r x y ==>
;                     (forall (any_result: FStar.ReflexiveTransitiveClosure._closure r x y).
;                         FStar.Nonempty.nonempty_elim (FStar.ReflexiveTransitiveClosure._closure r
;                               x
;                               y) ==
;                         any_result ==>
;                         p x /\
;                         (forall (any_result: Prims.unit)
;                             (any_result: Prims.squash (p y))
;                             (any_result:
;                             Prims.squash (FStar.Nonempty.nonempty (Prims.squash (p y)))).
;                             FStar.Nonempty.nonempty (Prims.squash (p y)) ==> p y))))) /\
;     (forall (any_result:
;         (x: a
;             -> Prims.squash (forall (y: a).
;                     p x /\ FStar.ReflexiveTransitiveClosure.closure r x y ==> p y)))
;         (any_result:
;         Prims.squash (forall (x: a) (y: a).
;               p x /\ FStar.ReflexiveTransitiveClosure.closure r x y ==> p y))
;         (any_result:
;         Prims.squash (forall (x: a) (y: a).
;               p x /\ FStar.ReflexiveTransitiveClosure.closure r x y ==> p y)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let stable_on_closure’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel a @x0))
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 a))
       (HasType @x3 (Tm_refine_ce6ac83a19a70869be03a9757191b6c1 a @x0 @x2 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.ReflexiveTransitiveClosure.fsti(71,11-71,81); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
              (forall ((@x6 Term) (@x7 Term))
               (! (implies
                 (and
                  (HasType @x6 @x0)
                  (HasType @x7 @x0)
                  ;; def=FStar.ReflexiveTransitiveClosure.fsti(71,50-71,53); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
                  (Valid
                   ;; def=FStar.ReflexiveTransitiveClosure.fsti(71,50-71,53); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
                   (ApplyTT @x2 @x6))
                  ;; def=FStar.ReflexiveTransitiveClosure.fsti(71,57-71,72); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
                  (Valid
                   ;; def=FStar.ReflexiveTransitiveClosure.fsti(71,57-71,72); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok a) @x0) @x1)
                     @x6)
                    @x7)))
                 ;; def=FStar.ReflexiveTransitiveClosure.fsti(71,77-71,80); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
                 (or
                  label_2
                  ;; def=FStar.ReflexiveTransitiveClosure.fsti(71,77-71,80); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
                  (Valid
                   ;; def=FStar.ReflexiveTransitiveClosure.fsti(71,77-71,80); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
                   (ApplyTT @x2 @x7))))
                :pattern
                 ((ApplyTT
                   (ApplyTT
                    (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok a) @x0) @x1)
                    @x6)
                   @x7))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
         (and
          ;; def=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 @x0)
             ;; def=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
             (forall ((@x6 Term))
              (! (implies
                (HasType @x6 @x0)
                ;; def=FStar.ReflexiveTransitiveClosure.fst(128,2-129,69); use=FStar.ReflexiveTransitiveClosure.fst(128,2-129,69)
                (forall ((@x7 Term))
                 (! (implies
                   (HasType @x7 (Tm_refine_dc17caa349303c89ad7d4fd48732da58 a @x2 @x5 @x0 @x1 @x6))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                   (and
                    ;; def=FStar.ReflexiveTransitiveClosure.fst(111,27-111,61); use=FStar.ReflexiveTransitiveClosure.fst(129,41-129,43)
                    (forall ((@x8 Term) (@x9 Term))
                     (! (implies
                       (and
                        (HasType @x8 @x0)
                        (HasType @x9 @x0)
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(111,40-111,43); use=FStar.ReflexiveTransitiveClosure.fst(129,41-129,43)
                        (Valid
                         ;; def=FStar.ReflexiveTransitiveClosure.fst(111,40-111,43); use=FStar.ReflexiveTransitiveClosure.fst(129,41-129,43)
                         (ApplyTT @x2 @x8))
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(111,47-111,52); use=FStar.ReflexiveTransitiveClosure.fst(129,41-129,43)
                        (Valid
                         ;; def=FStar.ReflexiveTransitiveClosure.fst(111,47-111,52); use=FStar.ReflexiveTransitiveClosure.fst(129,41-129,43)
                         (ApplyTT (ApplyTT @x1 @x8) @x9)))
                       ;; def=FStar.ReflexiveTransitiveClosure.fst(111,57-111,60); use=FStar.ReflexiveTransitiveClosure.fst(129,41-129,43)
                       (or
                        label_3
                        ;; def=FStar.ReflexiveTransitiveClosure.fst(111,57-111,60); use=FStar.ReflexiveTransitiveClosure.fst(129,41-129,43)
                        (Valid
                         ;; def=FStar.ReflexiveTransitiveClosure.fst(111,57-111,60); use=FStar.ReflexiveTransitiveClosure.fst(129,41-129,43)
                         (ApplyTT @x2 @x9))))
                      :qid @query.7))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 Prims.unit)
                       ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                       (and
                        ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(129,18-129,36)
                        (or
                         label_4
                         ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(129,18-129,36)
                         (Valid
                          ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(129,18-129,36)
                          (FStar.Nonempty.nonempty
                           a
                           (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x5 @x6))))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType @x9 (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 a))
                            ;; def=Prims.fst(322,26-322,41); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                            (= @x9 (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x5 @x6)))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType
                                @x10
                                (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x5 @x6))
                               ;; def=FStar.ReflexiveTransitiveClosure.fst(114,5-129,65); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                               (=
                                (FStar.Nonempty.nonempty_elim
                                 a
                                 (FStar.ReflexiveTransitiveClosure._closure a @x0 @x1 @x5 @x6))
                                @x10))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                              (and
                               ;; def=FStar.ReflexiveTransitiveClosure.fst(115,16-115,21); use=FStar.ReflexiveTransitiveClosure.fst(129,66-129,68)
                               (or
                                label_5
                                ;; def=FStar.ReflexiveTransitiveClosure.fst(115,16-115,21); use=FStar.ReflexiveTransitiveClosure.fst(129,66-129,68)
                                (Valid
                                 ;; def=FStar.ReflexiveTransitiveClosure.fst(115,16-115,21); use=FStar.ReflexiveTransitiveClosure.fst(129,66-129,68)
                                 (ApplyTT @x2 @x5)))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                               (forall ((@x11 Term))
                                (! (implies
                                  (HasType @x11 Prims.unit)
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                                  (forall ((@x12 Term))
                                   (! (implies
                                     (HasType @x12 (Prims.squash (ApplyTT @x2 @x6)))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x13
                                          (Prims.squash
                                           (FStar.Nonempty.nonempty
                                            U_zero
                                            (Prims.squash (ApplyTT @x2 @x6)))))
                                         ;; def=FStar.Nonempty.fsti(20,31-20,41); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,16)
                                         (Valid
                                          ;; def=FStar.Nonempty.fsti(20,31-20,41); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,16)
                                          (FStar.Nonempty.nonempty
                                           U_zero
                                           (Prims.squash (ApplyTT @x2 @x6)))))
                                        ;; def=FStar.ReflexiveTransitiveClosure.fst(128,37-128,40); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                                        (or
                                         label_6
                                         ;; def=FStar.ReflexiveTransitiveClosure.fst(128,37-128,40); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                                         (Valid
                                          ;; def=FStar.ReflexiveTransitiveClosure.fst(128,37-128,40); use=FStar.ReflexiveTransitiveClosure.fst(129,2-129,69)
                                          (ApplyTT @x2 @x6))))
                                       :qid @query.13)))
                                    :qid @query.12)))
                                 :qid @query.11))))
                             :qid @query.10)))
                          :qid @query.9))))
                      :qid @query.8))))
                  :qid @query.6)))
               :qid @query.5)))
            :qid @query.4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (Tm_arrow_17994909c8d25c812f4ca6983e556804 @x0 a @x2 @x1))
             ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
             (forall ((@x6 Term))
              (! (implies
                (HasType @x6 (Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098 a @x0 @x2 @x1))
                ;; def=Prims.fst(419,66-419,102); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
                (forall ((@x7 Term))
                 (! (implies
                   (HasType @x7 (Tm_refine_b53bea75cf5a56ff3c00dd3eaf9d4098 a @x0 @x2 @x1))
                   ;; def=Prims.fst(419,90-419,102); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.ReflexiveTransitiveClosure.fst(127,2-129,69)
                    (ApplyTT @x4 @x7)))
                  :qid @query.16)))
               :qid @query.15)))
            :qid @query.14))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ReflexiveTransitiveClosure.stable_on_closure, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; x: a -> squash (p x x)
(declare-fun Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 (Term Term Universe) Term)
; x: a -> y: a -> z: a{p x y /\ p y z} -> squash (p x z)
(declare-fun Tm_arrow_8e1cd92b953c92abbbd0364cb979915d (Term Universe Term) Term)
; x: a -> y: a{r x y} -> squash (p x y)
(declare-fun Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 (Term Universe Term Term) Term)
(declare-fun Tm_refine_c89e03f73991239f906d5afd0114d1d1 (Universe Term Term Term Term) Term)
; interpretation_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.induct_; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-32,46); use=FStar.ReflexiveTransitiveClosure.fst(32,27-32,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x1 @x2 @u3))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-32,46); use=FStar.ReflexiveTransitiveClosure.fst(32,27-32,46)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Prims.squash (ApplyTT (ApplyTT @x2 @x4) @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x1 @x2 @u3)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1))
; interpretation_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.induct_; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x1 @u2 @x3))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u2 @x3 @x4 @x5 @x1)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Prims.squash (ApplyTT (ApplyTT @x3 @x4) @x6))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d.2))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x1 @u2 @x3)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d))
; interpretation_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.induct_; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x5 @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) (Prims.squash (ApplyTT (ApplyTT @x4 @x5) @x6))))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x1 @u2 @x3 @x4)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640))
; haseq for Tm_refine_c89e03f73991239f906d5afd0114d1d1
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.induct_; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64); use=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x4)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_c89e03f73991239f906d5afd0114d1d1))
  :named haseqTm_refine_c89e03f73991239f906d5afd0114d1d1))
; kinding_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.induct_; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-32,46); use=FStar.ReflexiveTransitiveClosure.fst(32,27-32,46)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1))
  :named kinding_Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1))
; kinding_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.induct_; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-34,82); use=FStar.ReflexiveTransitiveClosure.fst(34,30-34,82)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d))
  :named kinding_Tm_arrow_8e1cd92b953c92abbbd0364cb979915d))
; kinding_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.induct_; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(31,18-33,63); use=FStar.ReflexiveTransitiveClosure.fst(33,27-33,63)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640))
  :named kinding_Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640))
; refinement_interpretation
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.induct_; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64); use=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x6)
      ;; def=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53); use=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53); use=FStar.ReflexiveTransitiveClosure.fst(34,48-34,53)
       (ApplyTT (ApplyTT @x3 @x4) @x5))
      ;; def=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62); use=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62); use=FStar.ReflexiveTransitiveClosure.fst(34,57-34,62)
       (ApplyTT (ApplyTT @x3 @x5) @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_c89e03f73991239f906d5afd0114d1d1))
  :named refinement_interpretation_Tm_refine_c89e03f73991239f906d5afd0114d1d1))
; refinement kinding
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.induct_; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64); use=FStar.ReflexiveTransitiveClosure.fst(34,42-34,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_c89e03f73991239f906d5afd0114d1d1 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c89e03f73991239f906d5afd0114d1d1))
  :named refinement_kinding_Tm_refine_c89e03f73991239f906d5afd0114d1d1))
(push) ;; push{1
; universe local constant
(declare-fun uu___127 () Universe)
(declare-fun label_1 () Bool)






; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_c3e901df4713c2129f91bb8b0035dddb))
  :named @kick_partial_app_c3e901df4713c2129f91bb8b0035dddb))
; Encoding query formula : forall (a: Type)
;   (r: FStar.ReflexiveTransitiveClosure.binrel a)
;   (p: (_: a -> _: a -> Prims.prop))
;   (f_refl: (x: a -> Prims.squash (p x x)))
;   (f_step: (x: a -> y: a{r x y} -> Prims.squash (p x y)))
;   (f_closure: (x: a -> y: a -> z: a{p x y /\ p y z} -> Prims.squash (p x z)))
;   (x: a)
;   (y: a)
;   (xy: Prims.squash (FStar.ReflexiveTransitiveClosure.closure r x y)).
;   (* - Could not prove post-condition *)
;   FStar.Nonempty.nonempty (FStar.ReflexiveTransitiveClosure._closure r x y)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let induct’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___127))
       (HasType @x1 (FStar.ReflexiveTransitiveClosure.binrel uu___127 @x0))
       (HasType @x2 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 uu___127))
       (HasType @x3 (Tm_arrow_6bb5c157de66bbc1cdf06a0482ba11f1 @x0 @x2 uu___127))
       (HasType @x4 (Tm_arrow_a60eb9ae5cdfa34a92f99eb7fe92f640 @x0 uu___127 @x1 @x2))
       (HasType @x5 (Tm_arrow_8e1cd92b953c92abbbd0364cb979915d @x0 uu___127 @x2))
       (HasType @x6 @x0)
       (HasType @x7 @x0)
       (HasType
        @x8
        (Prims.squash
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok uu___127) @x0) @x1)
           @x6)
          @x7))))
      ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(138,2-138,9)
      (or
       label_1
       ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(138,2-138,9)
       (Valid
        ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.ReflexiveTransitiveClosure.fst(138,2-138,9)
        (FStar.Nonempty.nonempty
         uu___127
         (FStar.ReflexiveTransitiveClosure._closure uu___127 @x0 @x1 @x6 @x7)))))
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

; QUERY ID: (FStar.ReflexiveTransitiveClosure.induct, 1)
; STATUS: unsat
