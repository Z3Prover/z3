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

(push) ;; push{1
(push) ;; push{2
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
(declare-fun FStar.Tactics.CanonMonoid.Mult (Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Mult_@0 (Term) Universe)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Mult_@_0 (Term) Term)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Mult_@_1 (Term) Term)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Mult_@a (Term) Term)
; Constructor
(declare-fun FStar.Tactics.CanonMonoid.Unit (Universe Term) Term)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Unit_@0 (Term) Universe)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Unit_@a (Term) Term)
; Constructor
(declare-fun FStar.Tactics.CanonMonoid.Var (Universe Term Term) Term)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Var_@0 (Term) Universe)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Var_@_0 (Term) Term)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Var_@a (Term) Term)
; Constructor
(declare-fun FStar.Tactics.CanonMonoid.exp (Universe Term) Term)
; token
(declare-fun FStar.Tactics.CanonMonoid.exp@tok (Universe) Term)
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
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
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
(define-fun is-FStar.Tactics.CanonMonoid.Mult ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 144)
  (=
   __@x0
   (FStar.Tactics.CanonMonoid.Mult
    (FStar.Tactics.CanonMonoid.Mult_@0 __@x0)
    (FStar.Tactics.CanonMonoid.Mult_@a __@x0)
    (FStar.Tactics.CanonMonoid.Mult_@_0 __@x0)
    (FStar.Tactics.CanonMonoid.Mult_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.CanonMonoid.Unit ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 134)
  (=
   __@x0
   (FStar.Tactics.CanonMonoid.Unit
    (FStar.Tactics.CanonMonoid.Unit_@0 __@x0)
    (FStar.Tactics.CanonMonoid.Unit_@a __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.CanonMonoid.Var ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 139)
  (=
   __@x0
   (FStar.Tactics.CanonMonoid.Var
    (FStar.Tactics.CanonMonoid.Var_@0 __@x0)
    (FStar.Tactics.CanonMonoid.Var_@a __@x0)
    (FStar.Tactics.CanonMonoid.Var_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.V2.Derived.Goal_not_trivial ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 112) (= __@x0 FStar.Tactics.V2.Derived.Goal_not_trivial)))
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
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 144 (Term_constr_id (FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.Tactics.CanonMonoid.Mult))
  :named constructor_distinct_FStar.Tactics.CanonMonoid.Mult))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(33,4-33,8); use=FStar.Tactics.CanonMonoid.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 134 (Term_constr_id (FStar.Tactics.CanonMonoid.Unit @u0 @x1)))
    :pattern ((FStar.Tactics.CanonMonoid.Unit @u0 @x1))
    :qid constructor_distinct_FStar.Tactics.CanonMonoid.Unit))
  :named constructor_distinct_FStar.Tactics.CanonMonoid.Unit))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 139 (Term_constr_id (FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2)))
    :pattern ((FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Tactics.CanonMonoid.Var))
  :named constructor_distinct_FStar.Tactics.CanonMonoid.Var))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(32,5-32,8); use=FStar.Tactics.CanonMonoid.fst(32,5-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 127 (Term_constr_id (FStar.Tactics.CanonMonoid.exp @u0 @x1)))
    :pattern ((FStar.Tactics.CanonMonoid.exp @u0 @x1))
    :qid constructor_distinct_FStar.Tactics.CanonMonoid.exp))
  :named constructor_distinct_FStar.Tactics.CanonMonoid.exp))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)
      (FStar.Tactics.CanonMonoid.exp @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Tactics.CanonMonoid.exp @u1 @x5))
      (HasTypeFuel @u0 @x4 (FStar.Tactics.CanonMonoid.exp @u1 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)
       (FStar.Tactics.CanonMonoid.exp @u1 @x5)))
    :qid data_elim_FStar.Tactics.CanonMonoid.Mult))
  :named data_elim_FStar.Tactics.CanonMonoid.Mult))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(33,4-33,8); use=FStar.Tactics.CanonMonoid.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.CanonMonoid.Unit @u1 @x2)
      (FStar.Tactics.CanonMonoid.exp @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.CanonMonoid.Unit @u1 @x2)
       (FStar.Tactics.CanonMonoid.exp @u1 @x3)))
    :qid data_elim_FStar.Tactics.CanonMonoid.Unit))
  :named data_elim_FStar.Tactics.CanonMonoid.Unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3)
      (FStar.Tactics.CanonMonoid.exp @u1 @x4))
     (and (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3)
       (FStar.Tactics.CanonMonoid.exp @u1 @x4)))
    :qid data_elim_FStar.Tactics.CanonMonoid.Var))
  :named data_elim_FStar.Tactics.CanonMonoid.Var))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Tactics.CanonMonoid.exp @u1 @x2))
      (HasTypeFuel @u0 @x4 (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
     (HasTypeFuel
      @u0
      (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)
      (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)
       (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
    :qid data_typing_intro_FStar.Tactics.CanonMonoid.Mult@tok))
  :named data_typing_intro_FStar.Tactics.CanonMonoid.Mult@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(33,4-33,8); use=FStar.Tactics.CanonMonoid.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel
      @u0
      (FStar.Tactics.CanonMonoid.Unit @u1 @x2)
      (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.CanonMonoid.Unit @u1 @x2)
       (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
    :qid data_typing_intro_FStar.Tactics.CanonMonoid.Unit@tok))
  :named data_typing_intro_FStar.Tactics.CanonMonoid.Unit@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x2))
     (HasTypeFuel
      @u0
      (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3)
      (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3)
       (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
    :qid data_typing_intro_FStar.Tactics.CanonMonoid.Var@tok))
  :named data_typing_intro_FStar.Tactics.CanonMonoid.Var@tok))
; fresh token
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! (forall ((@u0 Universe))
   (! (= 128 (Term_constr_id (FStar.Tactics.CanonMonoid.exp@tok @u0)))
    :pattern ((FStar.Tactics.CanonMonoid.exp@tok @u0))
    :qid fresh_token_FStar.Tactics.CanonMonoid.exp@tok))
  :named fresh_token_FStar.Tactics.CanonMonoid.exp@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(32,5-32,8); use=FStar.Tactics.CanonMonoid.fst(32,5-32,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Tactics.CanonMonoid.exp @u2 @x3))
     (or
      (and
       (is-FStar.Tactics.CanonMonoid.Unit @x1)
       (= @u2 (FStar.Tactics.CanonMonoid.Unit_@0 @x1))
       (= @x3 (FStar.Tactics.CanonMonoid.Unit_@a @x1)))
      (and
       (is-FStar.Tactics.CanonMonoid.Var @x1)
       (= @u2 (FStar.Tactics.CanonMonoid.Var_@0 @x1))
       (= @x3 (FStar.Tactics.CanonMonoid.Var_@a @x1)))
      (and
       (is-FStar.Tactics.CanonMonoid.Mult @x1)
       (= @u2 (FStar.Tactics.CanonMonoid.Mult_@0 @x1))
       (= @x3 (FStar.Tactics.CanonMonoid.Mult_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Tactics.CanonMonoid.exp @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Tactics.CanonMonoid.exp))
  :named fuel_guarded_inversion_FStar.Tactics.CanonMonoid.exp))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! (and
   ;; def=FStar.Tactics.CanonMonoid.fst(32,5-32,8); use=FStar.Tactics.CanonMonoid.fst(32,5-32,8)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Tactics.CanonMonoid.exp@tok @u0))
     :pattern ((FStar.Tactics.CanonMonoid.exp@tok @u0))
     :qid kinding_FStar.Tactics.CanonMonoid.exp@tok))
   ;; def=FStar.Tactics.CanonMonoid.fst(32,5-32,8); use=FStar.Tactics.CanonMonoid.fst(32,5-32,8)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Tactics.CanonMonoid.exp @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Tactics.CanonMonoid.exp @u0 @x1))
     :qid kinding_FStar.Tactics.CanonMonoid.exp@tok.1)))
  :named kinding_FStar.Tactics.CanonMonoid.exp@tok))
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
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Tactics.CanonMonoid.Mult_@0 (FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3)) @u0)
    :pattern ((FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Mult_@0))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Mult_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Tactics.CanonMonoid.Mult_@_0 (FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3)) @x2)
    :pattern ((FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Mult_@_0))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Mult_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Tactics.CanonMonoid.Mult_@_1 (FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3)) @x3)
    :pattern ((FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Mult_@_1))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Mult_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Tactics.CanonMonoid.Mult_@a (FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3)) @x1)
    :pattern ((FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Mult_@a))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Mult_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(33,4-33,8); use=FStar.Tactics.CanonMonoid.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Tactics.CanonMonoid.Unit_@0 (FStar.Tactics.CanonMonoid.Unit @u0 @x1)) @u0)
    :pattern ((FStar.Tactics.CanonMonoid.Unit @u0 @x1))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Unit_@0))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Unit_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(33,4-33,8); use=FStar.Tactics.CanonMonoid.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Tactics.CanonMonoid.Unit_@a (FStar.Tactics.CanonMonoid.Unit @u0 @x1)) @x1)
    :pattern ((FStar.Tactics.CanonMonoid.Unit @u0 @x1))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Unit_@a))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Unit_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Tactics.CanonMonoid.Var_@0 (FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Var_@0))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Var_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Tactics.CanonMonoid.Var_@_0 (FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Var_@_0))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Var_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Tactics.CanonMonoid.Var_@a (FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Var_@a))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Var_@a))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)
      (FStar.Tactics.CanonMonoid.exp @u1 @x5))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)
       (FStar.Tactics.CanonMonoid.exp @u1 @x5)))
    :qid subterm_ordering_FStar.Tactics.CanonMonoid.Mult))
  :named subterm_ordering_FStar.Tactics.CanonMonoid.Mult))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3)
      (FStar.Tactics.CanonMonoid.exp @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3)
       (FStar.Tactics.CanonMonoid.exp @u1 @x4)))
    :qid subterm_ordering_FStar.Tactics.CanonMonoid.Var))
  :named subterm_ordering_FStar.Tactics.CanonMonoid.Var))
; name-token correspondence
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(32,5-32,8); use=FStar.Tactics.CanonMonoid.fst(32,5-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Tactics.CanonMonoid.exp@tok @u0) @x1)
     (FStar.Tactics.CanonMonoid.exp @u0 @x1))
    :pattern ((ApplyTT (FStar.Tactics.CanonMonoid.exp@tok @u0) @x1))
    :pattern ((FStar.Tactics.CanonMonoid.exp @u0 @x1))
    :qid token_correspondence_FStar.Tactics.CanonMonoid.exp@tok))
  :named token_correspondence_FStar.Tactics.CanonMonoid.exp@tok))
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
(push) ;; push{3
; universe local constant
(declare-fun uu___39 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type).
;   Prims.hasEq a /\
;   (forall (a: Type). {:pattern Prims.hasEq (FStar.Tactics.CanonMonoid.exp a)}
;       Prims.hasEq a ==> Prims.hasEq (FStar.Tactics.CanonMonoid.exp a)) ==>
;   (forall (_0: a).
;       (* - Failed to prove that the type\n    ‘FStar.Tactics.CanonMonoid.exp’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;       Prims.hasEq a) /\
;   (forall (_0: FStar.Tactics.CanonMonoid.exp a) (_1: FStar.Tactics.CanonMonoid.exp a).
;       Prims.hasEq (FStar.Tactics.CanonMonoid.exp a) /\ Prims.hasEq (FStar.Tactics.CanonMonoid.exp a)
;   )
; Context: While encoding a query
; While typechecking the top-level declaration ‘type FStar.Tactics.CanonMonoid.exp’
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
       (HasType @x0 (Tm_type uu___39))
       ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
       (Valid
        ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
        (Prims.hasEq uu___39 @x0))
       ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Tm_type uu___39))
           ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
           (Valid
            ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
            (Prims.hasEq uu___39 @x1)))
          ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
          (Valid
           ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
           (Prims.hasEq uu___39 (FStar.Tactics.CanonMonoid.exp uu___39 @x1))))
         :pattern ((Prims.hasEq uu___39 (FStar.Tactics.CanonMonoid.exp uu___39 @x1)))
         :qid @query.1)))
      ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
      (and
       ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 @x0)
          ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(34,10-34,11)
          (or
           label_1
           ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
           (Valid
            ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
            (Prims.hasEq uu___39 @x0))))
         :qid @query.2))
       ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
       (forall ((@x1 Term) (@x2 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.Tactics.CanonMonoid.exp uu___39 @x0))
           (HasType @x2 (FStar.Tactics.CanonMonoid.exp uu___39 @x0)))
          ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
          (and
           ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(35,11-35,16)
           (or
            label_2
            ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
            (Valid
             ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
             (Prims.hasEq uu___39 (FStar.Tactics.CanonMonoid.exp uu___39 @x0))))
           ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(35,20-35,25)
           (or
            label_3
            ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
            (Valid
             ;; def=FStar.Tactics.CanonMonoid.fst(32,0-35,34); use=FStar.Tactics.CanonMonoid.fst(32,0-35,34)
             (Prims.hasEq uu___39 (FStar.Tactics.CanonMonoid.exp uu___39 @x0))))))
         :qid @query.3))))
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

; QUERY ID: (FStar.Tactics.CanonMonoid.exp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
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
(declare-fun FStar.Tactics.CanonMonoid.Mult (Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Mult_@0 (Term) Universe)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Mult_@_0 (Term) Term)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Mult_@_1 (Term) Term)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Mult_@a (Term) Term)
; Constructor
(declare-fun FStar.Tactics.CanonMonoid.Unit (Universe Term) Term)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Unit_@0 (Term) Universe)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Unit_@a (Term) Term)
; Constructor
(declare-fun FStar.Tactics.CanonMonoid.Var (Universe Term Term) Term)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Var_@0 (Term) Universe)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Var_@_0 (Term) Term)
; Projector
(declare-fun FStar.Tactics.CanonMonoid.Var_@a (Term) Term)
; Constructor
(declare-fun FStar.Tactics.CanonMonoid.exp (Universe Term) Term)
; token
(declare-fun FStar.Tactics.CanonMonoid.exp@tok (Universe) Term)
(declare-fun FStar.Tactics.CanonMonoid.uu___is_Var (Universe Term Term) Term)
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
(declare-fun Tm_refine_59e8d6a16366b741ddf1d8b12f8ecb69 (Universe Term) Term)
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
(define-fun is-FStar.Tactics.CanonMonoid.Mult ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 165)
  (=
   __@x0
   (FStar.Tactics.CanonMonoid.Mult
    (FStar.Tactics.CanonMonoid.Mult_@0 __@x0)
    (FStar.Tactics.CanonMonoid.Mult_@a __@x0)
    (FStar.Tactics.CanonMonoid.Mult_@_0 __@x0)
    (FStar.Tactics.CanonMonoid.Mult_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.CanonMonoid.Unit ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 155)
  (=
   __@x0
   (FStar.Tactics.CanonMonoid.Unit
    (FStar.Tactics.CanonMonoid.Unit_@0 __@x0)
    (FStar.Tactics.CanonMonoid.Unit_@a __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.CanonMonoid.Var ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 160)
  (=
   __@x0
   (FStar.Tactics.CanonMonoid.Var
    (FStar.Tactics.CanonMonoid.Var_@0 __@x0)
    (FStar.Tactics.CanonMonoid.Var_@a __@x0)
    (FStar.Tactics.CanonMonoid.Var_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.V2.Derived.Goal_not_trivial ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 112) (= __@x0 FStar.Tactics.V2.Derived.Goal_not_trivial)))
; Assumption: FStar.Tactics.CanonMonoid.exp__uu___haseq
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp__uu___haseq; Namespace FStar.Tactics.CanonMonoid
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (FStar.Tactics.CanonMonoid.exp @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Tactics.CanonMonoid.exp @u0 @x1)))
      :qid assumption_FStar.Tactics.CanonMonoid.exp__uu___haseq.1))
    :qid assumption_FStar.Tactics.CanonMonoid.exp__uu___haseq))
  :named assumption_FStar.Tactics.CanonMonoid.exp__uu___haseq))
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
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 165 (Term_constr_id (FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.Tactics.CanonMonoid.Mult))
  :named constructor_distinct_FStar.Tactics.CanonMonoid.Mult))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(33,4-33,8); use=FStar.Tactics.CanonMonoid.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 155 (Term_constr_id (FStar.Tactics.CanonMonoid.Unit @u0 @x1)))
    :pattern ((FStar.Tactics.CanonMonoid.Unit @u0 @x1))
    :qid constructor_distinct_FStar.Tactics.CanonMonoid.Unit))
  :named constructor_distinct_FStar.Tactics.CanonMonoid.Unit))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 160 (Term_constr_id (FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2)))
    :pattern ((FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Tactics.CanonMonoid.Var))
  :named constructor_distinct_FStar.Tactics.CanonMonoid.Var))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(32,5-32,8); use=FStar.Tactics.CanonMonoid.fst(32,5-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 148 (Term_constr_id (FStar.Tactics.CanonMonoid.exp @u0 @x1)))
    :pattern ((FStar.Tactics.CanonMonoid.exp @u0 @x1))
    :qid constructor_distinct_FStar.Tactics.CanonMonoid.exp))
  :named constructor_distinct_FStar.Tactics.CanonMonoid.exp))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)
      (FStar.Tactics.CanonMonoid.exp @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Tactics.CanonMonoid.exp @u1 @x5))
      (HasTypeFuel @u0 @x4 (FStar.Tactics.CanonMonoid.exp @u1 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)
       (FStar.Tactics.CanonMonoid.exp @u1 @x5)))
    :qid data_elim_FStar.Tactics.CanonMonoid.Mult))
  :named data_elim_FStar.Tactics.CanonMonoid.Mult))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(33,4-33,8); use=FStar.Tactics.CanonMonoid.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.CanonMonoid.Unit @u1 @x2)
      (FStar.Tactics.CanonMonoid.exp @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.CanonMonoid.Unit @u1 @x2)
       (FStar.Tactics.CanonMonoid.exp @u1 @x3)))
    :qid data_elim_FStar.Tactics.CanonMonoid.Unit))
  :named data_elim_FStar.Tactics.CanonMonoid.Unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3)
      (FStar.Tactics.CanonMonoid.exp @u1 @x4))
     (and (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3)
       (FStar.Tactics.CanonMonoid.exp @u1 @x4)))
    :qid data_elim_FStar.Tactics.CanonMonoid.Var))
  :named data_elim_FStar.Tactics.CanonMonoid.Var))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Tactics.CanonMonoid.exp @u1 @x2))
      (HasTypeFuel @u0 @x4 (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
     (HasTypeFuel
      @u0
      (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)
      (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)
       (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
    :qid data_typing_intro_FStar.Tactics.CanonMonoid.Mult@tok))
  :named data_typing_intro_FStar.Tactics.CanonMonoid.Mult@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(33,4-33,8); use=FStar.Tactics.CanonMonoid.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel
      @u0
      (FStar.Tactics.CanonMonoid.Unit @u1 @x2)
      (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.CanonMonoid.Unit @u1 @x2)
       (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
    :qid data_typing_intro_FStar.Tactics.CanonMonoid.Unit@tok))
  :named data_typing_intro_FStar.Tactics.CanonMonoid.Unit@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x2))
     (HasTypeFuel
      @u0
      (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3)
      (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3)
       (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
    :qid data_typing_intro_FStar.Tactics.CanonMonoid.Var@tok))
  :named data_typing_intro_FStar.Tactics.CanonMonoid.Var@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.uu___is_Var; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.CanonMonoid.uu___is_Var @u0 @x1 @x2)
     (BoxBool (is-FStar.Tactics.CanonMonoid.Var @x2)))
    :pattern ((FStar.Tactics.CanonMonoid.uu___is_Var @u0 @x1 @x2))
    :qid disc_equation_FStar.Tactics.CanonMonoid.Var))
  :named disc_equation_FStar.Tactics.CanonMonoid.Var))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! (forall ((@u0 Universe))
   (! (= 149 (Term_constr_id (FStar.Tactics.CanonMonoid.exp@tok @u0)))
    :pattern ((FStar.Tactics.CanonMonoid.exp@tok @u0))
    :qid fresh_token_FStar.Tactics.CanonMonoid.exp@tok))
  :named fresh_token_FStar.Tactics.CanonMonoid.exp@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(32,5-32,8); use=FStar.Tactics.CanonMonoid.fst(32,5-32,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Tactics.CanonMonoid.exp @u2 @x3))
     (or
      (and
       (is-FStar.Tactics.CanonMonoid.Unit @x1)
       (= @u2 (FStar.Tactics.CanonMonoid.Unit_@0 @x1))
       (= @x3 (FStar.Tactics.CanonMonoid.Unit_@a @x1)))
      (and
       (is-FStar.Tactics.CanonMonoid.Var @x1)
       (= @u2 (FStar.Tactics.CanonMonoid.Var_@0 @x1))
       (= @x3 (FStar.Tactics.CanonMonoid.Var_@a @x1)))
      (and
       (is-FStar.Tactics.CanonMonoid.Mult @x1)
       (= @u2 (FStar.Tactics.CanonMonoid.Mult_@0 @x1))
       (= @x3 (FStar.Tactics.CanonMonoid.Mult_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Tactics.CanonMonoid.exp @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Tactics.CanonMonoid.exp))
  :named fuel_guarded_inversion_FStar.Tactics.CanonMonoid.exp))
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
; haseq for Tm_refine_59e8d6a16366b741ddf1d8b12f8ecb69
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.__proj__Var__item___0; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_59e8d6a16366b741ddf1d8b12f8ecb69 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Tactics.CanonMonoid.exp @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_59e8d6a16366b741ddf1d8b12f8ecb69 @u0 @x1))))
    :qid haseqTm_refine_59e8d6a16366b741ddf1d8b12f8ecb69))
  :named haseqTm_refine_59e8d6a16366b741ddf1d8b12f8ecb69))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! (and
   ;; def=FStar.Tactics.CanonMonoid.fst(32,5-32,8); use=FStar.Tactics.CanonMonoid.fst(32,5-32,8)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Tactics.CanonMonoid.exp@tok @u0))
     :pattern ((FStar.Tactics.CanonMonoid.exp@tok @u0))
     :qid kinding_FStar.Tactics.CanonMonoid.exp@tok))
   ;; def=FStar.Tactics.CanonMonoid.fst(32,5-32,8); use=FStar.Tactics.CanonMonoid.fst(32,5-32,8)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Tactics.CanonMonoid.exp @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Tactics.CanonMonoid.exp @u0 @x1))
     :qid kinding_FStar.Tactics.CanonMonoid.exp@tok.1)))
  :named kinding_FStar.Tactics.CanonMonoid.exp@tok))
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
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Tactics.CanonMonoid.Mult_@0 (FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3)) @u0)
    :pattern ((FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Mult_@0))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Mult_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Tactics.CanonMonoid.Mult_@_0 (FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3)) @x2)
    :pattern ((FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Mult_@_0))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Mult_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Tactics.CanonMonoid.Mult_@_1 (FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3)) @x3)
    :pattern ((FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Mult_@_1))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Mult_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Tactics.CanonMonoid.Mult_@a (FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3)) @x1)
    :pattern ((FStar.Tactics.CanonMonoid.Mult @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Mult_@a))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Mult_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(33,4-33,8); use=FStar.Tactics.CanonMonoid.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Tactics.CanonMonoid.Unit_@0 (FStar.Tactics.CanonMonoid.Unit @u0 @x1)) @u0)
    :pattern ((FStar.Tactics.CanonMonoid.Unit @u0 @x1))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Unit_@0))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Unit_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(33,4-33,8); use=FStar.Tactics.CanonMonoid.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Tactics.CanonMonoid.Unit_@a (FStar.Tactics.CanonMonoid.Unit @u0 @x1)) @x1)
    :pattern ((FStar.Tactics.CanonMonoid.Unit @u0 @x1))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Unit_@a))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Unit_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Tactics.CanonMonoid.Var_@0 (FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Var_@0))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Var_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Tactics.CanonMonoid.Var_@_0 (FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Var_@_0))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Var_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Tactics.CanonMonoid.Var_@a (FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Tactics.CanonMonoid.Var @u0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.CanonMonoid.Var_@a))
  :named projection_inverse_FStar.Tactics.CanonMonoid.Var_@a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.__proj__Var__item___0; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_59e8d6a16366b741ddf1d8b12f8ecb69 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Tactics.CanonMonoid.exp @u2 @x3))
      ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
      (BoxBool_proj_0 (FStar.Tactics.CanonMonoid.uu___is_Var @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_59e8d6a16366b741ddf1d8b12f8ecb69 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_59e8d6a16366b741ddf1d8b12f8ecb69))
  :named refinement_interpretation_Tm_refine_59e8d6a16366b741ddf1d8b12f8ecb69))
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
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.__proj__Var__item___0; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_59e8d6a16366b741ddf1d8b12f8ecb69 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_59e8d6a16366b741ddf1d8b12f8ecb69 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_59e8d6a16366b741ddf1d8b12f8ecb69))
  :named refinement_kinding_Tm_refine_59e8d6a16366b741ddf1d8b12f8ecb69))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)
      (FStar.Tactics.CanonMonoid.exp @u1 @x5))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.CanonMonoid.Mult @u1 @x2 @x3 @x4)
       (FStar.Tactics.CanonMonoid.exp @u1 @x5)))
    :qid subterm_ordering_FStar.Tactics.CanonMonoid.Mult))
  :named subterm_ordering_FStar.Tactics.CanonMonoid.Mult))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3)
      (FStar.Tactics.CanonMonoid.exp @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.CanonMonoid.Var @u1 @x2 @x3)
       (FStar.Tactics.CanonMonoid.exp @u1 @x4)))
    :qid subterm_ordering_FStar.Tactics.CanonMonoid.Var))
  :named subterm_ordering_FStar.Tactics.CanonMonoid.Var))
; name-token correspondence
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.exp; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Unit; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Var; Namespace FStar.Tactics.CanonMonoid; Name FStar.Tactics.CanonMonoid.Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(32,5-32,8); use=FStar.Tactics.CanonMonoid.fst(32,5-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Tactics.CanonMonoid.exp@tok @u0) @x1)
     (FStar.Tactics.CanonMonoid.exp @u0 @x1))
    :pattern ((ApplyTT (FStar.Tactics.CanonMonoid.exp@tok @u0) @x1))
    :pattern ((FStar.Tactics.CanonMonoid.exp @u0 @x1))
    :qid token_correspondence_FStar.Tactics.CanonMonoid.exp@tok))
  :named token_correspondence_FStar.Tactics.CanonMonoid.exp@tok))
; free var typing
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.uu___is_Var; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Tactics.CanonMonoid.exp @u0 @x1)))
     (HasType (FStar.Tactics.CanonMonoid.uu___is_Var @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Tactics.CanonMonoid.uu___is_Var @u0 @x1 @x2))
    :qid typing_FStar.Tactics.CanonMonoid.uu___is_Var))
  :named typing_FStar.Tactics.CanonMonoid.uu___is_Var))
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
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
(push) ;; push{1
; universe local constant
(declare-fun uu___39 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (projectee: _: FStar.Tactics.CanonMonoid.exp a {Var? _}).
;   (* - Could not prove post-condition *) ~(Var? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Var__item___0’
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
       (HasType @x0 (Tm_type uu___39))
       (HasType @x1 (Tm_refine_59e8d6a16366b741ddf1d8b12f8ecb69 uu___39 @x0))
       ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
       (not
        ;; def=FStar.Tactics.CanonMonoid.fst(34,4-34,7); use=FStar.Tactics.CanonMonoid.fst(34,4-34,7)
        (BoxBool_proj_0 (FStar.Tactics.CanonMonoid.uu___is_Var uu___39 @x0 @x1))))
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

; QUERY ID: (FStar.Tactics.CanonMonoid.__proj__Var__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.CanonMonoid.uu___is_Mult (Universe Term Term) Term)
(declare-fun Tm_refine_4fbfc98f84dc3491d4069042586817bb (Universe Term) Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.uu___is_Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.CanonMonoid.uu___is_Mult @u0 @x1 @x2)
     (BoxBool (is-FStar.Tactics.CanonMonoid.Mult @x2)))
    :pattern ((FStar.Tactics.CanonMonoid.uu___is_Mult @u0 @x1 @x2))
    :qid disc_equation_FStar.Tactics.CanonMonoid.Mult))
  :named disc_equation_FStar.Tactics.CanonMonoid.Mult))
; haseq for Tm_refine_4fbfc98f84dc3491d4069042586817bb
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.__proj__Mult__item___0; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4fbfc98f84dc3491d4069042586817bb @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Tactics.CanonMonoid.exp @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_4fbfc98f84dc3491d4069042586817bb @u0 @x1))))
    :qid haseqTm_refine_4fbfc98f84dc3491d4069042586817bb))
  :named haseqTm_refine_4fbfc98f84dc3491d4069042586817bb))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.__proj__Mult__item___0; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4fbfc98f84dc3491d4069042586817bb @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Tactics.CanonMonoid.exp @u2 @x3))
      ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
      (BoxBool_proj_0 (FStar.Tactics.CanonMonoid.uu___is_Mult @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4fbfc98f84dc3491d4069042586817bb @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_4fbfc98f84dc3491d4069042586817bb))
  :named refinement_interpretation_Tm_refine_4fbfc98f84dc3491d4069042586817bb))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.__proj__Mult__item___0; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_4fbfc98f84dc3491d4069042586817bb @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4fbfc98f84dc3491d4069042586817bb @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4fbfc98f84dc3491d4069042586817bb))
  :named refinement_kinding_Tm_refine_4fbfc98f84dc3491d4069042586817bb))
; free var typing
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.uu___is_Mult; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Tactics.CanonMonoid.exp @u0 @x1)))
     (HasType (FStar.Tactics.CanonMonoid.uu___is_Mult @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Tactics.CanonMonoid.uu___is_Mult @u0 @x1 @x2))
    :qid typing_FStar.Tactics.CanonMonoid.uu___is_Mult))
  :named typing_FStar.Tactics.CanonMonoid.uu___is_Mult))
(push) ;; push{1
; universe local constant
(declare-fun uu___39 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (projectee: _: FStar.Tactics.CanonMonoid.exp a {Mult? _}).
;   (* - Could not prove post-condition *) ~(Mult? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Mult__item___0’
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
       (HasType @x0 (Tm_type uu___39))
       (HasType @x1 (Tm_refine_4fbfc98f84dc3491d4069042586817bb uu___39 @x0))
       ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
       (not
        ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
        (BoxBool_proj_0 (FStar.Tactics.CanonMonoid.uu___is_Mult uu___39 @x0 @x1))))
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

; QUERY ID: (FStar.Tactics.CanonMonoid.__proj__Mult__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___39 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (projectee: _: FStar.Tactics.CanonMonoid.exp a {Mult? _}).
;   (* - Could not prove post-condition *) ~(Mult? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Mult__item___1’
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
       (HasType @x0 (Tm_type uu___39))
       (HasType @x1 (Tm_refine_4fbfc98f84dc3491d4069042586817bb uu___39 @x0))
       ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
       (not
        ;; def=FStar.Tactics.CanonMonoid.fst(35,4-35,8); use=FStar.Tactics.CanonMonoid.fst(35,4-35,8)
        (BoxBool_proj_0 (FStar.Tactics.CanonMonoid.uu___is_Mult uu___39 @x0 @x1))))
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

; QUERY ID: (FStar.Tactics.CanonMonoid.__proj__Mult__item___1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.CanonMonoid.uu___is_Unit (Universe Term Term) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.string () Term)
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
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.uu___is_Unit; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(33,4-33,8); use=FStar.Tactics.CanonMonoid.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.CanonMonoid.uu___is_Unit @u0 @x1 @x2)
     (BoxBool (is-FStar.Tactics.CanonMonoid.Unit @x2)))
    :pattern ((FStar.Tactics.CanonMonoid.uu___is_Unit @u0 @x1 @x2))
    :qid disc_equation_FStar.Tactics.CanonMonoid.Unit))
  :named disc_equation_FStar.Tactics.CanonMonoid.Unit))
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
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.uu___is_Unit; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(33,4-33,8); use=FStar.Tactics.CanonMonoid.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Tactics.CanonMonoid.exp @u0 @x1)))
     (HasType (FStar.Tactics.CanonMonoid.uu___is_Unit @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Tactics.CanonMonoid.uu___is_Unit @u0 @x1 @x2))
    :qid typing_FStar.Tactics.CanonMonoid.uu___is_Unit))
  :named typing_FStar.Tactics.CanonMonoid.uu___is_Unit))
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
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
(push) ;; push{1
; universe local constant
(declare-fun uu___281 () Universe)
; a : Type (Type)
(declare-fun x_8d5990322352ace7f565b1306c28bbbe_1 () Term)
; binder_x_8d5990322352ace7f565b1306c28bbbe_1
;;; Fact-ids: 
(assert
 (! (HasType x_8d5990322352ace7f565b1306c28bbbe_1 (Tm_type uu___281))
  :named binder_x_8d5990322352ace7f565b1306c28bbbe_1))
; a_to_string : _: a -> Prims.string (_: a -> Prims.string)
(declare-fun x_8a66ef0fd33dbef52db4783a6d226a61_2 () Term)
; _: a -> string
(declare-fun Tm_arrow_30a14eb2d0c810bf947018d45af52535 (Universe) Term)
; kinding_Tm_arrow_30a14eb2d0c810bf947018d45af52535
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,24-37,54); use=FStar.Tactics.CanonMonoid.fst(37,45-37,54)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_30a14eb2d0c810bf947018d45af52535 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_30a14eb2d0c810bf947018d45af52535 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_30a14eb2d0c810bf947018d45af52535))
  :named kinding_Tm_arrow_30a14eb2d0c810bf947018d45af52535))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,24-37,54); use=FStar.Tactics.CanonMonoid.fst(37,45-37,54)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_30a14eb2d0c810bf947018d45af52535 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_30a14eb2d0c810bf947018d45af52535 @u2)))
    :qid FStar.Tactics.CanonMonoid_pre_typing_Tm_arrow_30a14eb2d0c810bf947018d45af52535))
  :named FStar.Tactics.CanonMonoid_pre_typing_Tm_arrow_30a14eb2d0c810bf947018d45af52535))
; interpretation_Tm_arrow_30a14eb2d0c810bf947018d45af52535
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,24-37,54); use=FStar.Tactics.CanonMonoid.fst(37,45-37,54)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_30a14eb2d0c810bf947018d45af52535 @u1))
     (and
      ;; def=FStar.Tactics.CanonMonoid.fst(37,24-37,54); use=FStar.Tactics.CanonMonoid.fst(37,45-37,54)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_8d5990322352ace7f565b1306c28bbbe_1)
         (HasType (ApplyTT @x0 @x2) Prims.string))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_30a14eb2d0c810bf947018d45af52535.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_30a14eb2d0c810bf947018d45af52535 @u1)))
    :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_30a14eb2d0c810bf947018d45af52535))
  :named FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_30a14eb2d0c810bf947018d45af52535))
; binder_x_8a66ef0fd33dbef52db4783a6d226a61_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_8a66ef0fd33dbef52db4783a6d226a61_2
   (Tm_arrow_30a14eb2d0c810bf947018d45af52535 uu___281))
  :named binder_x_8a66ef0fd33dbef52db4783a6d226a61_2))
; e : FStar.Tactics.CanonMonoid.exp a (FStar.Tactics.CanonMonoid.exp a)
(declare-fun x_f3ba55debb3c8f07acb352876a19d3ca_3 () Term)
; binder_x_f3ba55debb3c8f07acb352876a19d3ca_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_f3ba55debb3c8f07acb352876a19d3ca_3
   (FStar.Tactics.CanonMonoid.exp uu___281 x_8d5990322352ace7f565b1306c28bbbe_1))
  :named binder_x_f3ba55debb3c8f07acb352876a19d3ca_3))
; _: a -> string
(declare-fun Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f (Term Universe) Term)
; kinding_Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,24-37,54); use=FStar.Tactics.CanonMonoid.fst(37,45-37,54)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f))
  :named kinding_Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,24-37,54); use=FStar.Tactics.CanonMonoid.fst(37,45-37,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f @x2 @u3)))
    :qid FStar.Tactics.CanonMonoid_pre_typing_Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f))
  :named FStar.Tactics.CanonMonoid_pre_typing_Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f))
; interpretation_Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,24-37,54); use=FStar.Tactics.CanonMonoid.fst(37,45-37,54)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f @x1 @u2))
     (and
      ;; def=FStar.Tactics.CanonMonoid.fst(37,24-37,54); use=FStar.Tactics.CanonMonoid.fst(37,45-37,54)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.string))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f @x1 @u2)))
    :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f))
  :named FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f))
(declare-fun Tm_refine_16c2e0cb93fee1681a5c0d70a5323215 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,57-42,63); use=FStar.Tactics.CanonMonoid.fst(37,57-42,63)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_16c2e0cb93fee1681a5c0d70a5323215 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_16c2e0cb93fee1681a5c0d70a5323215 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_16c2e0cb93fee1681a5c0d70a5323215))
  :named refinement_kinding_Tm_refine_16c2e0cb93fee1681a5c0d70a5323215))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,57-42,63); use=FStar.Tactics.CanonMonoid.fst(37,57-42,63)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_16c2e0cb93fee1681a5c0d70a5323215 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Tactics.CanonMonoid.exp @u2 @x3))
      ;; def=FStar.Tactics.CanonMonoid.fst(38,2-42,63); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
      ;; def=FStar.Tactics.CanonMonoid.fst(38,2-42,63); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
      (Valid
       ;; def=FStar.Tactics.CanonMonoid.fst(38,2-42,63); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
       (Prims.precedes
        @u2
        @u2
        (FStar.Tactics.CanonMonoid.exp @u2 @x3)
        (FStar.Tactics.CanonMonoid.exp @u2 x_8d5990322352ace7f565b1306c28bbbe_1)
        @x1
        x_f3ba55debb3c8f07acb352876a19d3ca_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_16c2e0cb93fee1681a5c0d70a5323215 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_16c2e0cb93fee1681a5c0d70a5323215))
  :named refinement_interpretation_Tm_refine_16c2e0cb93fee1681a5c0d70a5323215))
; haseq for Tm_refine_16c2e0cb93fee1681a5c0d70a5323215
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,57-42,63); use=FStar.Tactics.CanonMonoid.fst(37,57-42,63)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_16c2e0cb93fee1681a5c0d70a5323215 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Tactics.CanonMonoid.exp @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_16c2e0cb93fee1681a5c0d70a5323215 @u0 @x1))))
    :qid haseqTm_refine_16c2e0cb93fee1681a5c0d70a5323215))
  :named haseqTm_refine_16c2e0cb93fee1681a5c0d70a5323215))
(declare-fun FStar.Tactics.CanonMonoid.exp_to_string (Universe Term Term Term) Term)


; a_to_string: (_: a -> string) -> e: exp a {e << e} -> string
(declare-fun Tm_arrow_d344991640ac081dc0fe25c29d271c21 (Universe) Term)
; kinding_Tm_arrow_d344991640ac081dc0fe25c29d271c21
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,24-42,63); use=FStar.Tactics.CanonMonoid.fst(37,26-42,63)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d344991640ac081dc0fe25c29d271c21 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d344991640ac081dc0fe25c29d271c21 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d344991640ac081dc0fe25c29d271c21))
  :named kinding_Tm_arrow_d344991640ac081dc0fe25c29d271c21))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,24-42,63); use=FStar.Tactics.CanonMonoid.fst(37,26-42,63)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d344991640ac081dc0fe25c29d271c21 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d344991640ac081dc0fe25c29d271c21 @u2)))
    :qid FStar.Tactics.CanonMonoid_pre_typing_Tm_arrow_d344991640ac081dc0fe25c29d271c21))
  :named FStar.Tactics.CanonMonoid_pre_typing_Tm_arrow_d344991640ac081dc0fe25c29d271c21))
; interpretation_Tm_arrow_d344991640ac081dc0fe25c29d271c21
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,24-42,63); use=FStar.Tactics.CanonMonoid.fst(37,26-42,63)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d344991640ac081dc0fe25c29d271c21 @u1))
     (and
      ;; def=FStar.Tactics.CanonMonoid.fst(37,24-42,63); use=FStar.Tactics.CanonMonoid.fst(37,26-42,63)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f @x2 @u1))
          (HasType @x4 (Tm_refine_16c2e0cb93fee1681a5c0d70a5323215 @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) Prims.string))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_d344991640ac081dc0fe25c29d271c21.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.CanonMonoid.fst(37,24-42,63); use=FStar.Tactics.CanonMonoid.fst(37,26-42,63)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_d344991640ac081dc0fe25c29d271c21.2))
      ;; def=FStar.Tactics.CanonMonoid.fst(37,24-42,63); use=FStar.Tactics.CanonMonoid.fst(37,26-42,63)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_d344991640ac081dc0fe25c29d271c21.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d344991640ac081dc0fe25c29d271c21 @u1)))
    :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_d344991640ac081dc0fe25c29d271c21))
  :named FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_d344991640ac081dc0fe25c29d271c21))
(declare-fun FStar.Tactics.CanonMonoid.exp_to_string@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,8-37,21); use=FStar.Tactics.CanonMonoid.fst(37,8-37,21)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.CanonMonoid.fst(37,8-37,21); use=FStar.Tactics.CanonMonoid.fst(37,8-37,21)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Tactics.CanonMonoid.exp_to_string@tok @u0) @x1) @x2) @x3)
       (FStar.Tactics.CanonMonoid.exp_to_string @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (FStar.Tactics.CanonMonoid.exp_to_string@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.Tactics.CanonMonoid.exp_to_string @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Tactics.CanonMonoid.exp_to_string.1))
    :pattern ((FStar.Tactics.CanonMonoid.exp_to_string@tok @u0))
    :qid token_correspondence_FStar.Tactics.CanonMonoid.exp_to_string))
  :named token_correspondence_FStar.Tactics.CanonMonoid.exp_to_string))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,8-37,21); use=FStar.Tactics.CanonMonoid.fst(37,8-37,21)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Tactics.CanonMonoid.exp_to_string@tok @u0)
     (Tm_arrow_d344991640ac081dc0fe25c29d271c21 @u0))
    :pattern ((FStar.Tactics.CanonMonoid.exp_to_string@tok @u0))
    :qid function_token_typing_FStar.Tactics.CanonMonoid.exp_to_string))
  :named function_token_typing_FStar.Tactics.CanonMonoid.exp_to_string))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(37,8-37,21); use=FStar.Tactics.CanonMonoid.fst(37,8-37,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_0303cf969a6d3ae246bffc55e2ac913f @x1 @u0))
      (HasType @x3 (Tm_refine_16c2e0cb93fee1681a5c0d70a5323215 @u0 @x1)))
     (HasType (FStar.Tactics.CanonMonoid.exp_to_string @u0 @x1 @x2 @x3) Prims.string))
    :pattern ((FStar.Tactics.CanonMonoid.exp_to_string @u0 @x1 @x2 @x3))
    :qid typing_FStar.Tactics.CanonMonoid.exp_to_string))
  :named typing_FStar.Tactics.CanonMonoid.exp_to_string))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.string).
;   (forall (x: Prims.string). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Unit? e) /\ ~(Var? e) /\ ~(Mult? e) ==> Prims.l_False) /\
;   (~(Unit? e) ==>
;     ~(Var? e) ==>
;     (forall (b: FStar.Tactics.CanonMonoid.exp a) (b: FStar.Tactics.CanonMonoid.exp a).
;         e == FStar.Tactics.CanonMonoid.Mult b b ==>
;         b << e /\
;         (forall (any_result: FStar.Tactics.CanonMonoid.exp a).
;             b == any_result ==>
;             (forall (any_result: Prims.string).
;                 FStar.Tactics.CanonMonoid.exp_to_string a_to_string b == any_result ==> b << e))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec exp_to_string’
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
       (HasType @x0 (Prims.pure_post U_zero Prims.string))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
      (and
       (implies
        ;; def=FStar.Tactics.CanonMonoid.fst(37,57-37,58); use=FStar.Tactics.CanonMonoid.fst(38,8-38,9)
        (and
         ;; def=FStar.Tactics.CanonMonoid.fst(37,57-37,58); use=FStar.Tactics.CanonMonoid.fst(38,8-38,9)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(37,57-37,58); use=FStar.Tactics.CanonMonoid.fst(38,8-38,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Unit
            uu___281
            x_8d5990322352ace7f565b1306c28bbbe_1
            x_f3ba55debb3c8f07acb352876a19d3ca_3)))
         ;; def=FStar.Tactics.CanonMonoid.fst(37,57-37,58); use=FStar.Tactics.CanonMonoid.fst(38,8-38,9)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(37,57-37,58); use=FStar.Tactics.CanonMonoid.fst(38,8-38,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Var
            uu___281
            x_8d5990322352ace7f565b1306c28bbbe_1
            x_f3ba55debb3c8f07acb352876a19d3ca_3)))
         ;; def=FStar.Tactics.CanonMonoid.fst(37,57-37,58); use=FStar.Tactics.CanonMonoid.fst(38,8-38,9)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(37,57-37,58); use=FStar.Tactics.CanonMonoid.fst(38,8-38,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Mult
            uu___281
            x_8d5990322352ace7f565b1306c28bbbe_1
            x_f3ba55debb3c8f07acb352876a19d3ca_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,18-355,39); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
        (and
         ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(37,57-37,58); use=FStar.Tactics.CanonMonoid.fst(38,8-38,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Unit
            uu___281
            x_8d5990322352ace7f565b1306c28bbbe_1
            x_f3ba55debb3c8f07acb352876a19d3ca_3)))
         ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(37,57-37,58); use=FStar.Tactics.CanonMonoid.fst(38,8-38,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Var
            uu___281
            x_8d5990322352ace7f565b1306c28bbbe_1
            x_f3ba55debb3c8f07acb352876a19d3ca_3))))
        ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
        (forall ((@x1 Term))
         (! (implies
           (HasType
            @x1
            (FStar.Tactics.CanonMonoid.exp uu___281 x_8d5990322352ace7f565b1306c28bbbe_1))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType
                @x2
                (FStar.Tactics.CanonMonoid.exp uu___281 x_8d5990322352ace7f565b1306c28bbbe_1))
               ;; def=FStar.Tactics.CanonMonoid.fst(37,57-41,14); use=FStar.Tactics.CanonMonoid.fst(38,8-41,14)
               (=
                x_f3ba55debb3c8f07acb352876a19d3ca_3
                (FStar.Tactics.CanonMonoid.Mult
                 uu___281
                 x_8d5990322352ace7f565b1306c28bbbe_1
                 @x1
                 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
              (and
               ;; def=FStar.Tactics.CanonMonoid.fst(38,2-42,63); use=FStar.Tactics.CanonMonoid.fst(41,55-41,57)
               (or
                label_2
                ;; def=FStar.Tactics.CanonMonoid.fst(38,2-42,63); use=FStar.Tactics.CanonMonoid.fst(41,55-41,57)
                (Valid
                 ;; def=FStar.Tactics.CanonMonoid.fst(38,2-42,63); use=FStar.Tactics.CanonMonoid.fst(41,55-41,57)
                 (Prims.precedes
                  uu___281
                  uu___281
                  (FStar.Tactics.CanonMonoid.exp uu___281 x_8d5990322352ace7f565b1306c28bbbe_1)
                  (FStar.Tactics.CanonMonoid.exp uu___281 x_8d5990322352ace7f565b1306c28bbbe_1)
                  @x1
                  x_f3ba55debb3c8f07acb352876a19d3ca_3)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (FStar.Tactics.CanonMonoid.exp uu___281 x_8d5990322352ace7f565b1306c28bbbe_1))
                   ;; def=FStar.Tactics.CanonMonoid.fst(37,57-41,11); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
                   (= @x1 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 Prims.string)
                      ;; def=Prims.fst(573,11-573,13); use=FStar.Tactics.CanonMonoid.fst(38,2-42,63)
                      (=
                       (FStar.Tactics.CanonMonoid.exp_to_string
                        uu___281
                        x_8d5990322352ace7f565b1306c28bbbe_1
                        x_8a66ef0fd33dbef52db4783a6d226a61_2
                        @x1)
                       @x4))
                     ;; def=FStar.Tactics.CanonMonoid.fst(38,2-42,63); use=FStar.Tactics.CanonMonoid.fst(42,55-42,57)
                     (or
                      label_3
                      ;; def=FStar.Tactics.CanonMonoid.fst(38,2-42,63); use=FStar.Tactics.CanonMonoid.fst(42,55-42,57)
                      (Valid
                       ;; def=FStar.Tactics.CanonMonoid.fst(38,2-42,63); use=FStar.Tactics.CanonMonoid.fst(42,55-42,57)
                       (Prims.precedes
                        uu___281
                        uu___281
                        (FStar.Tactics.CanonMonoid.exp uu___281 x_8d5990322352ace7f565b1306c28bbbe_1)
                        (FStar.Tactics.CanonMonoid.exp uu___281 x_8d5990322352ace7f565b1306c28bbbe_1)
                        @x2
                        x_f3ba55debb3c8f07acb352876a19d3ca_3))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.CanonMonoid.exp_to_string, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Algebra.Monoid.Monoid (Universe Term Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Algebra.Monoid.Monoid_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.Monoid.Monoid_@associativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.Monoid.Monoid_@left_unitality (Term) Term)
; Projector
(declare-fun FStar.Algebra.Monoid.Monoid_@m (Term) Term)
; Projector
(declare-fun FStar.Algebra.Monoid.Monoid_@mult (Term) Term)
; Projector
(declare-fun FStar.Algebra.Monoid.Monoid_@right_unitality (Term) Term)
; Projector
(declare-fun FStar.Algebra.Monoid.Monoid_@unit (Term) Term)
(declare-fun FStar.Algebra.Monoid.associativity_lemma (Universe Term Term) Term)
(declare-fun FStar.Algebra.Monoid.left_unitality_lemma (Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Algebra.Monoid.monoid (Universe Term) Term)
; token
(declare-fun FStar.Algebra.Monoid.monoid@tok (Universe) Term)
(declare-fun FStar.Algebra.Monoid.right_unitality_lemma (Universe Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_9fe43ea578162b025105b54f8c92c195 (Term Universe Term Term) Term)
(declare-fun Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 (Term Universe Term Term) Term)
(declare-fun Tm_abs_aae8e44e94204ab25237f29d76e45f99 (Term Universe Term) Term)
(declare-fun Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_da50ab613c96608d7b80cc04e28f7cbc (Term Universe Term Term) Term)
; _: m -> _: m -> m
(declare-fun Tm_arrow_d64d4275ed8e577d65d5c1671754751b (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
; Discriminator definition
(define-fun is-FStar.Algebra.Monoid.Monoid ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 144)
  (=
   __@x0
   (FStar.Algebra.Monoid.Monoid
    (FStar.Algebra.Monoid.Monoid_@0 __@x0)
    (FStar.Algebra.Monoid.Monoid_@m __@x0)
    (FStar.Algebra.Monoid.Monoid_@unit __@x0)
    (FStar.Algebra.Monoid.Monoid_@mult __@x0)
    (FStar.Algebra.Monoid.Monoid_@right_unitality __@x0)
    (FStar.Algebra.Monoid.Monoid_@left_unitality __@x0)
    (FStar.Algebra.Monoid.Monoid_@associativity __@x0)))))
; interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.Monoid.right_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(29,27-29,28); use=FStar.Algebra.Monoid.fst(29,47-29,58)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2))
     (and
      ;; def=FStar.Algebra.Monoid.fst(29,27-29,28); use=FStar.Algebra.Monoid.fst(29,47-29,58)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.Monoid.fst(29,27-29,28); use=FStar.Algebra.Monoid.fst(29,47-29,58)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2)))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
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
; Assumption: FStar.Algebra.Monoid.monoid__uu___haseq
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid__uu___haseq; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
         (! (implies
           (and
            (HasType @x2 @x1)
            (HasType @x3 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0))
            (HasType @x4 (Prims.squash (FStar.Algebra.Monoid.right_unitality_lemma @u0 @x1 @x2 @x3)))
            (HasType @x5 (Prims.squash (FStar.Algebra.Monoid.left_unitality_lemma @u0 @x1 @x2 @x3)))
            (HasType @x6 (Prims.squash (FStar.Algebra.Monoid.associativity_lemma @u0 @x1 @x3))))
           (and
            (Valid (Prims.hasEq @u0 @x1))
            (Valid (Prims.hasEq @u0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
            (Valid
             (Prims.hasEq
              U_zero
              (Prims.squash (FStar.Algebra.Monoid.right_unitality_lemma @u0 @x1 @x2 @x3))))
            (Valid
             (Prims.hasEq
              U_zero
              (Prims.squash (FStar.Algebra.Monoid.left_unitality_lemma @u0 @x1 @x2 @x3))))
            (Valid
             (Prims.hasEq
              U_zero
              (Prims.squash (FStar.Algebra.Monoid.associativity_lemma @u0 @x1 @x3))))))
          :qid assumption_FStar.Algebra.Monoid.monoid__uu___haseq.2)))
       (Valid (Prims.hasEq @u0 (FStar.Algebra.Monoid.monoid @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Algebra.Monoid.monoid @u0 @x1)))
      :qid assumption_FStar.Algebra.Monoid.monoid__uu___haseq.1))
    :qid assumption_FStar.Algebra.Monoid.monoid__uu___haseq))
  :named assumption_FStar.Algebra.Monoid.monoid__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(40,4-40,10); use=FStar.Algebra.Monoid.fst(40,4-40,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= 144 (Term_constr_id (FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
    :pattern ((FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid constructor_distinct_FStar.Algebra.Monoid.Monoid))
  :named constructor_distinct_FStar.Algebra.Monoid.Monoid))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(39,5-39,11); use=FStar.Algebra.Monoid.fst(39,5-39,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 135 (Term_constr_id (FStar.Algebra.Monoid.monoid @u0 @x1)))
    :pattern ((FStar.Algebra.Monoid.monoid @u0 @x1))
    :qid constructor_distinct_FStar.Algebra.Monoid.monoid))
  :named constructor_distinct_FStar.Algebra.Monoid.monoid))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(40,4-40,10); use=FStar.Algebra.Monoid.fst(40,4-40,10)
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
      (FStar.Algebra.Monoid.Monoid @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Algebra.Monoid.monoid @u1 @x8))
     (and
      (HasTypeFuel @u0 @x8 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x8)
      (HasTypeFuel @u0 @x4 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x8 @u1))
      (HasTypeFuel
       @u0
       @x5
       (Prims.squash (FStar.Algebra.Monoid.right_unitality_lemma @u1 @x8 @x3 @x4)))
      (HasTypeFuel
       @u0
       @x6
       (Prims.squash (FStar.Algebra.Monoid.left_unitality_lemma @u1 @x8 @x3 @x4)))
      (HasTypeFuel @u0 @x7 (Prims.squash (FStar.Algebra.Monoid.associativity_lemma @u1 @x8 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.Monoid.Monoid @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (FStar.Algebra.Monoid.monoid @u1 @x8)))
    :qid data_elim_FStar.Algebra.Monoid.Monoid))
  :named data_elim_FStar.Algebra.Monoid.Monoid))
; data constructor typing intro
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(40,4-40,10); use=FStar.Algebra.Monoid.fst(40,4-40,10)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1))
      (HasTypeFuel
       @u0
       @x5
       (Prims.squash (FStar.Algebra.Monoid.right_unitality_lemma @u1 @x2 @x3 @x4)))
      (HasTypeFuel
       @u0
       @x6
       (Prims.squash (FStar.Algebra.Monoid.left_unitality_lemma @u1 @x2 @x3 @x4)))
      (HasTypeFuel @u0 @x7 (Prims.squash (FStar.Algebra.Monoid.associativity_lemma @u1 @x2 @x4))))
     (HasTypeFuel
      @u0
      (FStar.Algebra.Monoid.Monoid @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Algebra.Monoid.monoid @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.Monoid.Monoid @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (FStar.Algebra.Monoid.monoid @u1 @x2)))
    :qid data_typing_intro_FStar.Algebra.Monoid.Monoid@tok))
  :named data_typing_intro_FStar.Algebra.Monoid.Monoid@tok))
; Equation for FStar.Algebra.Monoid.associativity_lemma
;;; Fact-ids: Name FStar.Algebra.Monoid.associativity_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(35,4-35,23); use=FStar.Algebra.Monoid.fst(35,4-35,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.associativity_lemma @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u0 @x2)))
    :pattern ((FStar.Algebra.Monoid.associativity_lemma @u0 @x1 @x2))
    :qid defn_equation_FStar.Algebra.Monoid.associativity_lemma))
  :named defn_equation_FStar.Algebra.Monoid.associativity_lemma))
; Equation for FStar.Algebra.Monoid.left_unitality_lemma
;;; Fact-ids: Name FStar.Algebra.Monoid.left_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(32,4-32,24); use=FStar.Algebra.Monoid.fst(32,4-32,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.Monoid.left_unitality_lemma @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_9fe43ea578162b025105b54f8c92c195 @x1 @u0 @x3 @x2)))
    :pattern ((FStar.Algebra.Monoid.left_unitality_lemma @u0 @x1 @x2 @x3))
    :qid defn_equation_FStar.Algebra.Monoid.left_unitality_lemma))
  :named defn_equation_FStar.Algebra.Monoid.left_unitality_lemma))
; Equation for FStar.Algebra.Monoid.right_unitality_lemma
;;; Fact-ids: Name FStar.Algebra.Monoid.right_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(29,4-29,25); use=FStar.Algebra.Monoid.fst(29,4-29,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.Monoid.right_unitality_lemma @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_da50ab613c96608d7b80cc04e28f7cbc @x1 @u0 @x3 @x2)))
    :pattern ((FStar.Algebra.Monoid.right_unitality_lemma @u0 @x1 @x2 @x3))
    :qid defn_equation_FStar.Algebra.Monoid.right_unitality_lemma))
  :named defn_equation_FStar.Algebra.Monoid.right_unitality_lemma))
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
; Equation for FStar.Algebra.Monoid.associativity_lemma
;;; Fact-ids: Name FStar.Algebra.Monoid.associativity_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(35,4-35,23); use=FStar.Algebra.Monoid.fst(35,4-35,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Algebra.Monoid.associativity_lemma @u0 @x1 @x2))
     ;; def=FStar.Algebra.Monoid.fst(36,2-36,64); use=FStar.Algebra.Monoid.fst(36,2-36,64)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1) (HasType @x5 @x1))
        ;; def=FStar.Algebra.Monoid.fst(36,20-36,64); use=FStar.Algebra.Monoid.fst(36,20-36,64)
        (=
         (ApplyTT (ApplyTT @x2 (ApplyTT (ApplyTT @x2 @x3) @x4)) @x5)
         (ApplyTT (ApplyTT @x2 @x3) (ApplyTT (ApplyTT @x2 @x4) @x5))))
       :qid equation_FStar.Algebra.Monoid.associativity_lemma.1)))
    :pattern ((FStar.Algebra.Monoid.associativity_lemma @u0 @x1 @x2))
    :qid equation_FStar.Algebra.Monoid.associativity_lemma))
  :named equation_FStar.Algebra.Monoid.associativity_lemma))
; Equation for FStar.Algebra.Monoid.left_unitality_lemma
;;; Fact-ids: Name FStar.Algebra.Monoid.left_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(32,4-32,24); use=FStar.Algebra.Monoid.fst(32,4-32,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (FStar.Algebra.Monoid.left_unitality_lemma @u0 @x1 @x2 @x3))
     ;; def=FStar.Algebra.Monoid.fst(33,2-33,31); use=FStar.Algebra.Monoid.fst(33,2-33,31)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=FStar.Algebra.Monoid.fst(33,16-33,31); use=FStar.Algebra.Monoid.fst(33,16-33,31)
        (= (ApplyTT (ApplyTT @x3 @x2) @x4) @x4))
       :qid equation_FStar.Algebra.Monoid.left_unitality_lemma.1)))
    :pattern ((FStar.Algebra.Monoid.left_unitality_lemma @u0 @x1 @x2 @x3))
    :qid equation_FStar.Algebra.Monoid.left_unitality_lemma))
  :named equation_FStar.Algebra.Monoid.left_unitality_lemma))
; Equation for FStar.Algebra.Monoid.right_unitality_lemma
;;; Fact-ids: Name FStar.Algebra.Monoid.right_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(29,4-29,25); use=FStar.Algebra.Monoid.fst(29,4-29,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (FStar.Algebra.Monoid.right_unitality_lemma @u0 @x1 @x2 @x3))
     ;; def=FStar.Algebra.Monoid.fst(30,2-30,31); use=FStar.Algebra.Monoid.fst(30,2-30,31)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=FStar.Algebra.Monoid.fst(30,16-30,31); use=FStar.Algebra.Monoid.fst(30,16-30,31)
        (= (ApplyTT (ApplyTT @x3 @x4) @x2) @x4))
       :qid equation_FStar.Algebra.Monoid.right_unitality_lemma.1)))
    :pattern ((FStar.Algebra.Monoid.right_unitality_lemma @u0 @x1 @x2 @x3))
    :qid equation_FStar.Algebra.Monoid.right_unitality_lemma))
  :named equation_FStar.Algebra.Monoid.right_unitality_lemma))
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
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe))
   (! (= 136 (Term_constr_id (FStar.Algebra.Monoid.monoid@tok @u0)))
    :pattern ((FStar.Algebra.Monoid.monoid@tok @u0))
    :qid fresh_token_FStar.Algebra.Monoid.monoid@tok))
  :named fresh_token_FStar.Algebra.Monoid.monoid@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(39,5-39,11); use=FStar.Algebra.Monoid.fst(39,5-39,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.Monoid.monoid @u2 @x3))
     (and
      (is-FStar.Algebra.Monoid.Monoid @x1)
      (= @u2 (FStar.Algebra.Monoid.Monoid_@0 @x1))
      (= @x3 (FStar.Algebra.Monoid.Monoid_@m @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Algebra.Monoid.monoid @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Algebra.Monoid.monoid))
  :named fuel_guarded_inversion_FStar.Algebra.Monoid.monoid))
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
; interpretation_Tm_abs_9fe43ea578162b025105b54f8c92c195
;;; Fact-ids: Name FStar.Algebra.Monoid.left_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(33,2-33,31); use=FStar.Algebra.Monoid.fst(33,2-33,31)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_9fe43ea578162b025105b54f8c92c195 @x1 @u2 @x3 @x4) @x0)
     (Prims.eq2 @u2 @x1 (ApplyTT (ApplyTT @x3 @x4) @x0) @x0))
    :pattern ((ApplyTT (Tm_abs_9fe43ea578162b025105b54f8c92c195 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_9fe43ea578162b025105b54f8c92c195))
  :named interpretation_Tm_abs_9fe43ea578162b025105b54f8c92c195))
; interpretation_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1
;;; Fact-ids: Name FStar.Algebra.Monoid.associativity_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(36,9-36,64); use=FStar.Algebra.Monoid.fst(36,9-36,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x1 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1))
  :named interpretation_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1))
; interpretation_Tm_abs_aae8e44e94204ab25237f29d76e45f99
;;; Fact-ids: Name FStar.Algebra.Monoid.associativity_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(36,9-36,64); use=FStar.Algebra.Monoid.fst(36,9-36,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_aae8e44e94204ab25237f29d76e45f99))
  :named interpretation_Tm_abs_aae8e44e94204ab25237f29d76e45f99))
; interpretation_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03
;;; Fact-ids: Name FStar.Algebra.Monoid.associativity_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(36,9-36,64); use=FStar.Algebra.Monoid.fst(36,9-36,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.eq2
      @u2
      @x1
      (ApplyTT (ApplyTT @x3 (ApplyTT (ApplyTT @x3 @x4) @x5)) @x0)
      (ApplyTT (ApplyTT @x3 @x4) (ApplyTT (ApplyTT @x3 @x5) @x0))))
    :pattern ((ApplyTT (Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03))
  :named interpretation_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03))
; interpretation_Tm_abs_da50ab613c96608d7b80cc04e28f7cbc
;;; Fact-ids: Name FStar.Algebra.Monoid.right_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(30,2-30,31); use=FStar.Algebra.Monoid.fst(30,2-30,31)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_da50ab613c96608d7b80cc04e28f7cbc @x1 @u2 @x3 @x4) @x0)
     (Prims.eq2 @u2 @x1 (ApplyTT (ApplyTT @x3 @x0) @x4) @x0))
    :pattern ((ApplyTT (Tm_abs_da50ab613c96608d7b80cc04e28f7cbc @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_da50ab613c96608d7b80cc04e28f7cbc))
  :named interpretation_Tm_abs_da50ab613c96608d7b80cc04e28f7cbc))
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! (and
   ;; def=FStar.Algebra.Monoid.fst(39,5-39,11); use=FStar.Algebra.Monoid.fst(39,5-39,11)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Algebra.Monoid.monoid@tok @u0))
     :pattern ((FStar.Algebra.Monoid.monoid@tok @u0))
     :qid kinding_FStar.Algebra.Monoid.monoid@tok))
   ;; def=FStar.Algebra.Monoid.fst(39,5-39,11); use=FStar.Algebra.Monoid.fst(39,5-39,11)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Algebra.Monoid.monoid @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Algebra.Monoid.monoid @u0 @x1))
     :qid kinding_FStar.Algebra.Monoid.monoid@tok.1)))
  :named kinding_FStar.Algebra.Monoid.monoid@tok))
; kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.Monoid.right_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(29,27-29,28); use=FStar.Algebra.Monoid.fst(29,47-29,58)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Algebra.Monoid.associativity_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(36,2-36,64); use=FStar.Algebra.Monoid.fst(36,2-36,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u0 @x2)))
     ;; def=FStar.Algebra.Monoid.fst(36,2-36,64); use=FStar.Algebra.Monoid.fst(36,2-36,64)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1) (HasType @x5 @x1))
        ;; def=FStar.Algebra.Monoid.fst(36,20-36,64); use=FStar.Algebra.Monoid.fst(36,20-36,64)
        (=
         (ApplyTT (ApplyTT @x2 (ApplyTT (ApplyTT @x2 @x3) @x4)) @x5)
         (ApplyTT (ApplyTT @x2 @x3) (ApplyTT (ApplyTT @x2 @x4) @x5))))
       :qid l_quant_interp_a63d6ce84371dae30eee063f4c362968.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u0 @x2))))
    :qid l_quant_interp_a63d6ce84371dae30eee063f4c362968))
  :named l_quant_interp_a63d6ce84371dae30eee063f4c362968))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Algebra.Monoid.right_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(30,2-30,31); use=FStar.Algebra.Monoid.fst(30,2-30,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_da50ab613c96608d7b80cc04e28f7cbc @x1 @u0 @x2 @x3)))
     ;; def=FStar.Algebra.Monoid.fst(30,2-30,31); use=FStar.Algebra.Monoid.fst(30,2-30,31)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=FStar.Algebra.Monoid.fst(30,16-30,31); use=FStar.Algebra.Monoid.fst(30,16-30,31)
        (= (ApplyTT (ApplyTT @x2 @x4) @x3) @x4))
       :qid l_quant_interp_a75f8a4317cb52ca983df5b55bfbdeb7.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_da50ab613c96608d7b80cc04e28f7cbc @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_a75f8a4317cb52ca983df5b55bfbdeb7))
  :named l_quant_interp_a75f8a4317cb52ca983df5b55bfbdeb7))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Algebra.Monoid.left_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(33,2-33,31); use=FStar.Algebra.Monoid.fst(33,2-33,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_9fe43ea578162b025105b54f8c92c195 @x1 @u0 @x2 @x3)))
     ;; def=FStar.Algebra.Monoid.fst(33,2-33,31); use=FStar.Algebra.Monoid.fst(33,2-33,31)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=FStar.Algebra.Monoid.fst(33,16-33,31); use=FStar.Algebra.Monoid.fst(33,16-33,31)
        (= (ApplyTT (ApplyTT @x2 @x3) @x4) @x4))
       :qid l_quant_interp_b3182459bfe17ee55d613c726e3e64a5.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_9fe43ea578162b025105b54f8c92c195 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_b3182459bfe17ee55d613c726e3e64a5))
  :named l_quant_interp_b3182459bfe17ee55d613c726e3e64a5))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(40,4-40,10); use=FStar.Algebra.Monoid.fst(40,4-40,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.Monoid.Monoid_@0 (FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @u0)
    :pattern ((FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.Monoid.Monoid_@0))
  :named projection_inverse_FStar.Algebra.Monoid.Monoid_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(40,4-40,10); use=FStar.Algebra.Monoid.fst(40,4-40,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.Monoid.Monoid_@associativity
      (FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x6)
    :pattern ((FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.Monoid.Monoid_@associativity))
  :named projection_inverse_FStar.Algebra.Monoid.Monoid_@associativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(40,4-40,10); use=FStar.Algebra.Monoid.fst(40,4-40,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.Monoid.Monoid_@left_unitality
      (FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x5)
    :pattern ((FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.Monoid.Monoid_@left_unitality))
  :named projection_inverse_FStar.Algebra.Monoid.Monoid_@left_unitality))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(40,4-40,10); use=FStar.Algebra.Monoid.fst(40,4-40,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.Monoid.Monoid_@m (FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x1)
    :pattern ((FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.Monoid.Monoid_@m))
  :named projection_inverse_FStar.Algebra.Monoid.Monoid_@m))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(40,4-40,10); use=FStar.Algebra.Monoid.fst(40,4-40,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.Monoid.Monoid_@mult (FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x3)
    :pattern ((FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.Monoid.Monoid_@mult))
  :named projection_inverse_FStar.Algebra.Monoid.Monoid_@mult))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(40,4-40,10); use=FStar.Algebra.Monoid.fst(40,4-40,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.Monoid.Monoid_@right_unitality
      (FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x4)
    :pattern ((FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.Monoid.Monoid_@right_unitality))
  :named projection_inverse_FStar.Algebra.Monoid.Monoid_@right_unitality))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(40,4-40,10); use=FStar.Algebra.Monoid.fst(40,4-40,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.Monoid.Monoid_@unit (FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x2)
    :pattern ((FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.Monoid.Monoid_@unit))
  :named projection_inverse_FStar.Algebra.Monoid.Monoid_@unit))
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
; refinement kinding
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
; subterm ordering
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(40,4-40,10); use=FStar.Algebra.Monoid.fst(40,4-40,10)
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
      (FStar.Algebra.Monoid.Monoid @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Algebra.Monoid.monoid @u1 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Algebra.Monoid.Monoid @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Algebra.Monoid.Monoid @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Algebra.Monoid.Monoid @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Algebra.Monoid.Monoid @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Algebra.Monoid.Monoid @u1 @x2 @x3 @x4 @x5 @x6 @x7)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.Monoid.Monoid @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (FStar.Algebra.Monoid.monoid @u1 @x8)))
    :qid subterm_ordering_FStar.Algebra.Monoid.Monoid))
  :named subterm_ordering_FStar.Algebra.Monoid.Monoid))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(39,5-39,11); use=FStar.Algebra.Monoid.fst(39,5-39,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Algebra.Monoid.monoid@tok @u0) @x1) (FStar.Algebra.Monoid.monoid @u0 @x1))
    :pattern ((ApplyTT (FStar.Algebra.Monoid.monoid@tok @u0) @x1))
    :pattern ((FStar.Algebra.Monoid.monoid @u0 @x1))
    :qid token_correspondence_FStar.Algebra.Monoid.monoid@tok))
  :named token_correspondence_FStar.Algebra.Monoid.monoid@tok))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.associativity_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(35,4-35,23); use=FStar.Algebra.Monoid.fst(35,4-35,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (FStar.Algebra.Monoid.associativity_lemma @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Algebra.Monoid.associativity_lemma @u0 @x1 @x2))
    :qid typing_FStar.Algebra.Monoid.associativity_lemma))
  :named typing_FStar.Algebra.Monoid.associativity_lemma))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.left_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(32,4-32,24); use=FStar.Algebra.Monoid.fst(32,4-32,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (FStar.Algebra.Monoid.left_unitality_lemma @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Algebra.Monoid.left_unitality_lemma @u0 @x1 @x2 @x3))
    :qid typing_FStar.Algebra.Monoid.left_unitality_lemma))
  :named typing_FStar.Algebra.Monoid.left_unitality_lemma))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.right_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(29,4-29,25); use=FStar.Algebra.Monoid.fst(29,4-29,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (FStar.Algebra.Monoid.right_unitality_lemma @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Algebra.Monoid.right_unitality_lemma @u0 @x1 @x2 @x3))
    :qid typing_FStar.Algebra.Monoid.right_unitality_lemma))
  :named typing_FStar.Algebra.Monoid.right_unitality_lemma))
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
; typing_Tm_abs_9fe43ea578162b025105b54f8c92c195
;;; Fact-ids: Name FStar.Algebra.Monoid.left_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(33,2-33,31); use=FStar.Algebra.Monoid.fst(33,2-33,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_9fe43ea578162b025105b54f8c92c195 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_9fe43ea578162b025105b54f8c92c195 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_9fe43ea578162b025105b54f8c92c195))
  :named typing_Tm_abs_9fe43ea578162b025105b54f8c92c195))
; typing_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1
;;; Fact-ids: Name FStar.Algebra.Monoid.associativity_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(36,9-36,64); use=FStar.Algebra.Monoid.fst(36,9-36,64)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1))
  :named typing_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1))
; typing_Tm_abs_aae8e44e94204ab25237f29d76e45f99
;;; Fact-ids: Name FStar.Algebra.Monoid.associativity_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(36,9-36,64); use=FStar.Algebra.Monoid.fst(36,9-36,64)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x0 @u1 @x2))
    :qid typing_Tm_abs_aae8e44e94204ab25237f29d76e45f99))
  :named typing_Tm_abs_aae8e44e94204ab25237f29d76e45f99))
; typing_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03
;;; Fact-ids: Name FStar.Algebra.Monoid.associativity_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(36,9-36,64); use=FStar.Algebra.Monoid.fst(36,9-36,64)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03))
  :named typing_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03))
; typing_Tm_abs_da50ab613c96608d7b80cc04e28f7cbc
;;; Fact-ids: Name FStar.Algebra.Monoid.right_unitality_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(30,2-30,31); use=FStar.Algebra.Monoid.fst(30,2-30,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_da50ab613c96608d7b80cc04e28f7cbc @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_da50ab613c96608d7b80cc04e28f7cbc @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_da50ab613c96608d7b80cc04e28f7cbc))
  :named typing_Tm_abs_da50ab613c96608d7b80cc04e28f7cbc))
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
(declare-fun uu___384 () Universe)
; a : Type (Type)
(declare-fun x_9b78a498cb5455b783cab5090ca056a3_1 () Term)
; binder_x_9b78a498cb5455b783cab5090ca056a3_1
;;; Fact-ids: 
(assert
 (! (HasType x_9b78a498cb5455b783cab5090ca056a3_1 (Tm_type uu___384))
  :named binder_x_9b78a498cb5455b783cab5090ca056a3_1))
; m : FStar.Algebra.Monoid.monoid a (FStar.Algebra.Monoid.monoid a)
(declare-fun x_d96ecbc2f34057bd2876493c88cb61c9_2 () Term)
; binder_x_d96ecbc2f34057bd2876493c88cb61c9_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_d96ecbc2f34057bd2876493c88cb61c9_2
   (FStar.Algebra.Monoid.monoid uu___384 x_9b78a498cb5455b783cab5090ca056a3_1))
  :named binder_x_d96ecbc2f34057bd2876493c88cb61c9_2))
; e : FStar.Tactics.CanonMonoid.exp a (FStar.Tactics.CanonMonoid.exp a)
(declare-fun x_d868f2db3c012afe794c548cedfa36a7_3 () Term)
; binder_x_d868f2db3c012afe794c548cedfa36a7_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_d868f2db3c012afe794c548cedfa36a7_3
   (FStar.Tactics.CanonMonoid.exp uu___384 x_9b78a498cb5455b783cab5090ca056a3_1))
  :named binder_x_d868f2db3c012afe794c548cedfa36a7_3))
(declare-fun Tm_refine_c1968f7d6c9745270123b70918aad900 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,27-48,62); use=FStar.Tactics.CanonMonoid.fst(44,27-48,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c1968f7d6c9745270123b70918aad900 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c1968f7d6c9745270123b70918aad900 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c1968f7d6c9745270123b70918aad900))
  :named refinement_kinding_Tm_refine_c1968f7d6c9745270123b70918aad900))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,27-48,62); use=FStar.Tactics.CanonMonoid.fst(44,27-48,62)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c1968f7d6c9745270123b70918aad900 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Tactics.CanonMonoid.exp @u2 @x3))
      ;; def=FStar.Tactics.CanonMonoid.fst(44,27-48,62); use=FStar.Tactics.CanonMonoid.fst(44,27-48,62)
      ;; def=FStar.Tactics.CanonMonoid.fst(44,27-48,62); use=FStar.Tactics.CanonMonoid.fst(44,27-48,62)
      (or
       ;; def=FStar.Tactics.CanonMonoid.fst(45,2-48,62); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
       (Valid
        ;; def=FStar.Tactics.CanonMonoid.fst(45,2-48,62); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
        (Prims.precedes
         @u2
         @u2
         (FStar.Algebra.Monoid.monoid @u2 @x3)
         (FStar.Algebra.Monoid.monoid @u2 x_9b78a498cb5455b783cab5090ca056a3_1)
         @x4
         x_d96ecbc2f34057bd2876493c88cb61c9_2))
       ;; def=FStar.Tactics.CanonMonoid.fst(44,27-48,62); use=FStar.Tactics.CanonMonoid.fst(44,27-48,62)
       (and
        ;; def=FStar.Tactics.CanonMonoid.fst(44,27-44,28); use=FStar.Tactics.CanonMonoid.fst(44,27-44,28)
        (Valid
         ;; def=FStar.Tactics.CanonMonoid.fst(44,27-44,28); use=FStar.Tactics.CanonMonoid.fst(44,27-44,28)
         (Prims.op_Equals_Equals_Equals
          @u2
          (FStar.Algebra.Monoid.monoid @u2 @x3)
          (FStar.Algebra.Monoid.monoid @u2 x_9b78a498cb5455b783cab5090ca056a3_1)
          @x4
          x_d96ecbc2f34057bd2876493c88cb61c9_2))
        ;; def=FStar.Tactics.CanonMonoid.fst(45,2-48,62); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
        (Valid
         ;; def=FStar.Tactics.CanonMonoid.fst(45,2-48,62); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
         (Prims.precedes
          @u2
          @u2
          (FStar.Tactics.CanonMonoid.exp @u2 @x3)
          (FStar.Tactics.CanonMonoid.exp @u2 x_9b78a498cb5455b783cab5090ca056a3_1)
          @x1
          x_d868f2db3c012afe794c548cedfa36a7_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c1968f7d6c9745270123b70918aad900 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c1968f7d6c9745270123b70918aad900))
  :named refinement_interpretation_Tm_refine_c1968f7d6c9745270123b70918aad900))
; haseq for Tm_refine_c1968f7d6c9745270123b70918aad900
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,27-48,62); use=FStar.Tactics.CanonMonoid.fst(44,27-48,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c1968f7d6c9745270123b70918aad900 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Tactics.CanonMonoid.exp @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_c1968f7d6c9745270123b70918aad900 @u0 @x1 @x2))))
    :qid haseqTm_refine_c1968f7d6c9745270123b70918aad900))
  :named haseqTm_refine_c1968f7d6c9745270123b70918aad900))
(declare-fun FStar.Tactics.CanonMonoid.mdenote (Universe Term Term Term) Term)

; m: monoid a -> e: exp a {m << m \/ m === m /\ e << e} -> a
(declare-fun Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9 (Universe) Term)
; kinding_Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,18-48,62); use=FStar.Tactics.CanonMonoid.fst(44,20-48,62)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9))
  :named kinding_Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,18-48,62); use=FStar.Tactics.CanonMonoid.fst(44,20-48,62)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9 @u2)))
    :qid FStar.Tactics.CanonMonoid_pre_typing_Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9))
  :named FStar.Tactics.CanonMonoid_pre_typing_Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9))
; interpretation_Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,18-48,62); use=FStar.Tactics.CanonMonoid.fst(44,20-48,62)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9 @u1))
     (and
      ;; def=FStar.Tactics.CanonMonoid.fst(44,18-48,62); use=FStar.Tactics.CanonMonoid.fst(44,20-48,62)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.Monoid.monoid @u1 @x2))
          (HasType @x4 (Tm_refine_c1968f7d6c9745270123b70918aad900 @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x2))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.CanonMonoid.fst(44,18-48,62); use=FStar.Tactics.CanonMonoid.fst(44,20-48,62)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9.2))
      ;; def=FStar.Tactics.CanonMonoid.fst(44,18-48,62); use=FStar.Tactics.CanonMonoid.fst(44,20-48,62)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Algebra.Monoid.monoid @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9 @u1)))
    :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9))
  :named FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9))
(declare-fun FStar.Tactics.CanonMonoid.mdenote@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,8-44,15); use=FStar.Tactics.CanonMonoid.fst(44,8-44,15)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.CanonMonoid.fst(44,8-44,15); use=FStar.Tactics.CanonMonoid.fst(44,8-44,15)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Tactics.CanonMonoid.mdenote@tok @u0) @x1) @x2) @x3)
       (FStar.Tactics.CanonMonoid.mdenote @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (FStar.Tactics.CanonMonoid.mdenote@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.Tactics.CanonMonoid.mdenote @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Tactics.CanonMonoid.mdenote.1))
    :pattern ((FStar.Tactics.CanonMonoid.mdenote@tok @u0))
    :qid token_correspondence_FStar.Tactics.CanonMonoid.mdenote))
  :named token_correspondence_FStar.Tactics.CanonMonoid.mdenote))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,8-44,15); use=FStar.Tactics.CanonMonoid.fst(44,8-44,15)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Tactics.CanonMonoid.mdenote@tok @u0)
     (Tm_arrow_f244d44c6fe780a1c5729d67f35eacf9 @u0))
    :pattern ((FStar.Tactics.CanonMonoid.mdenote@tok @u0))
    :qid function_token_typing_FStar.Tactics.CanonMonoid.mdenote))
  :named function_token_typing_FStar.Tactics.CanonMonoid.mdenote))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,8-44,15); use=FStar.Tactics.CanonMonoid.fst(44,8-44,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.Monoid.monoid @u0 @x1))
      (HasType @x3 (Tm_refine_c1968f7d6c9745270123b70918aad900 @u0 @x1 @x2)))
     (HasType (FStar.Tactics.CanonMonoid.mdenote @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Tactics.CanonMonoid.mdenote @u0 @x1 @x2 @x3))
    :qid typing_FStar.Tactics.CanonMonoid.mdenote))
  :named typing_FStar.Tactics.CanonMonoid.mdenote))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post a).
;   (forall (x: a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Unit? e) /\ ~(Var? e) /\ ~(Mult? e) ==> Prims.l_False) /\
;   (~(Unit? e) ==>
;     ~(Var? e) ==>
;     (forall (b: FStar.Tactics.CanonMonoid.exp a) (b: FStar.Tactics.CanonMonoid.exp a).
;         e == FStar.Tactics.CanonMonoid.Mult b b ==>
;         (m << m \/ b << e) /\
;         (forall (any_result: FStar.Tactics.CanonMonoid.exp a).
;             b == any_result ==>
;             (forall (any_result: a).
;                 FStar.Tactics.CanonMonoid.mdenote m b == any_result ==> m << m \/ b << e))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec mdenote’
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
       (HasType @x0 (Prims.pure_post uu___384 x_9b78a498cb5455b783cab5090ca056a3_1))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
      (and
       (implies
        ;; def=FStar.Tactics.CanonMonoid.fst(44,40-44,41); use=FStar.Tactics.CanonMonoid.fst(45,8-45,9)
        (and
         ;; def=FStar.Tactics.CanonMonoid.fst(44,40-44,41); use=FStar.Tactics.CanonMonoid.fst(45,8-45,9)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(44,40-44,41); use=FStar.Tactics.CanonMonoid.fst(45,8-45,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Unit
            uu___384
            x_9b78a498cb5455b783cab5090ca056a3_1
            x_d868f2db3c012afe794c548cedfa36a7_3)))
         ;; def=FStar.Tactics.CanonMonoid.fst(44,40-44,41); use=FStar.Tactics.CanonMonoid.fst(45,8-45,9)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(44,40-44,41); use=FStar.Tactics.CanonMonoid.fst(45,8-45,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Var
            uu___384
            x_9b78a498cb5455b783cab5090ca056a3_1
            x_d868f2db3c012afe794c548cedfa36a7_3)))
         ;; def=FStar.Tactics.CanonMonoid.fst(44,40-44,41); use=FStar.Tactics.CanonMonoid.fst(45,8-45,9)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(44,40-44,41); use=FStar.Tactics.CanonMonoid.fst(45,8-45,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Mult
            uu___384
            x_9b78a498cb5455b783cab5090ca056a3_1
            x_d868f2db3c012afe794c548cedfa36a7_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,18-355,39); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
        (and
         ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(44,40-44,41); use=FStar.Tactics.CanonMonoid.fst(45,8-45,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Unit
            uu___384
            x_9b78a498cb5455b783cab5090ca056a3_1
            x_d868f2db3c012afe794c548cedfa36a7_3)))
         ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(44,40-44,41); use=FStar.Tactics.CanonMonoid.fst(45,8-45,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Var
            uu___384
            x_9b78a498cb5455b783cab5090ca056a3_1
            x_d868f2db3c012afe794c548cedfa36a7_3))))
        ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
        (forall ((@x1 Term))
         (! (implies
           (HasType
            @x1
            (FStar.Tactics.CanonMonoid.exp uu___384 x_9b78a498cb5455b783cab5090ca056a3_1))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType
                @x2
                (FStar.Tactics.CanonMonoid.exp uu___384 x_9b78a498cb5455b783cab5090ca056a3_1))
               ;; def=FStar.Tactics.CanonMonoid.fst(44,40-48,14); use=FStar.Tactics.CanonMonoid.fst(45,8-48,14)
               (=
                x_d868f2db3c012afe794c548cedfa36a7_3
                (FStar.Tactics.CanonMonoid.Mult
                 uu___384
                 x_9b78a498cb5455b783cab5090ca056a3_1
                 @x1
                 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
              (and
               ;; def=FStar.Tactics.CanonMonoid.fst(44,27-48,62); use=FStar.Tactics.CanonMonoid.fst(48,44-48,46)
               (or
                label_2
                ;; def=FStar.Tactics.CanonMonoid.fst(45,2-48,62); use=FStar.Tactics.CanonMonoid.fst(48,44-48,46)
                (Valid
                 ;; def=FStar.Tactics.CanonMonoid.fst(45,2-48,62); use=FStar.Tactics.CanonMonoid.fst(48,44-48,46)
                 (Prims.precedes
                  uu___384
                  uu___384
                  (FStar.Algebra.Monoid.monoid uu___384 x_9b78a498cb5455b783cab5090ca056a3_1)
                  (FStar.Algebra.Monoid.monoid uu___384 x_9b78a498cb5455b783cab5090ca056a3_1)
                  x_d96ecbc2f34057bd2876493c88cb61c9_2
                  x_d96ecbc2f34057bd2876493c88cb61c9_2))
                ;; def=FStar.Tactics.CanonMonoid.fst(45,2-48,62); use=FStar.Tactics.CanonMonoid.fst(48,44-48,46)
                (Valid
                 ;; def=FStar.Tactics.CanonMonoid.fst(45,2-48,62); use=FStar.Tactics.CanonMonoid.fst(48,44-48,46)
                 (Prims.precedes
                  uu___384
                  uu___384
                  (FStar.Tactics.CanonMonoid.exp uu___384 x_9b78a498cb5455b783cab5090ca056a3_1)
                  (FStar.Tactics.CanonMonoid.exp uu___384 x_9b78a498cb5455b783cab5090ca056a3_1)
                  @x1
                  x_d868f2db3c012afe794c548cedfa36a7_3)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (FStar.Tactics.CanonMonoid.exp uu___384 x_9b78a498cb5455b783cab5090ca056a3_1))
                   ;; def=FStar.Tactics.CanonMonoid.fst(44,40-48,11); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
                   (= @x1 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 x_9b78a498cb5455b783cab5090ca056a3_1)
                      ;; def=FStar.Tactics.CanonMonoid.fst(45,2-48,62); use=FStar.Tactics.CanonMonoid.fst(45,2-48,62)
                      (=
                       (FStar.Tactics.CanonMonoid.mdenote
                        uu___384
                        x_9b78a498cb5455b783cab5090ca056a3_1
                        x_d96ecbc2f34057bd2876493c88cb61c9_2
                        @x1)
                       @x4))
                     ;; def=FStar.Tactics.CanonMonoid.fst(44,27-48,62); use=FStar.Tactics.CanonMonoid.fst(48,59-48,61)
                     (or
                      label_3
                      ;; def=FStar.Tactics.CanonMonoid.fst(45,2-48,62); use=FStar.Tactics.CanonMonoid.fst(48,59-48,61)
                      (Valid
                       ;; def=FStar.Tactics.CanonMonoid.fst(45,2-48,62); use=FStar.Tactics.CanonMonoid.fst(48,59-48,61)
                       (Prims.precedes
                        uu___384
                        uu___384
                        (FStar.Algebra.Monoid.monoid uu___384 x_9b78a498cb5455b783cab5090ca056a3_1)
                        (FStar.Algebra.Monoid.monoid uu___384 x_9b78a498cb5455b783cab5090ca056a3_1)
                        x_d96ecbc2f34057bd2876493c88cb61c9_2
                        x_d96ecbc2f34057bd2876493c88cb61c9_2))
                      ;; def=FStar.Tactics.CanonMonoid.fst(45,2-48,62); use=FStar.Tactics.CanonMonoid.fst(48,59-48,61)
                      (Valid
                       ;; def=FStar.Tactics.CanonMonoid.fst(45,2-48,62); use=FStar.Tactics.CanonMonoid.fst(48,59-48,61)
                       (Prims.precedes
                        uu___384
                        uu___384
                        (FStar.Tactics.CanonMonoid.exp uu___384 x_9b78a498cb5455b783cab5090ca056a3_1)
                        (FStar.Tactics.CanonMonoid.exp uu___384 x_9b78a498cb5455b783cab5090ca056a3_1)
                        @x2
                        x_d868f2db3c012afe794c548cedfa36a7_3))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.CanonMonoid.mdenote, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___359 () Universe)
; a : Type (Type)
(declare-fun x_77899e7ec15c030a413cc1e2990d57de_1 () Term)
; binder_x_77899e7ec15c030a413cc1e2990d57de_1
;;; Fact-ids: 
(assert
 (! (HasType x_77899e7ec15c030a413cc1e2990d57de_1 (Tm_type uu___359))
  :named binder_x_77899e7ec15c030a413cc1e2990d57de_1))
; m : FStar.Algebra.Monoid.monoid a (FStar.Algebra.Monoid.monoid a)
(declare-fun x_e64be3e29318af90afd0cd402546a7b7_2 () Term)
; binder_x_e64be3e29318af90afd0cd402546a7b7_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_e64be3e29318af90afd0cd402546a7b7_2
   (FStar.Algebra.Monoid.monoid uu___359 x_77899e7ec15c030a413cc1e2990d57de_1))
  :named binder_x_e64be3e29318af90afd0cd402546a7b7_2))
; xs : Prims.list a (Prims.list a)
(declare-fun x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3 () Term)
; binder_x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3
   (Prims.list uu___359 x_77899e7ec15c030a413cc1e2990d57de_1))
  :named binder_x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3))
(declare-fun Tm_refine_1dc2e12037a9436c3847885e158d548e (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,28-54,47); use=FStar.Tactics.CanonMonoid.fst(50,28-54,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1dc2e12037a9436c3847885e158d548e @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1dc2e12037a9436c3847885e158d548e @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1dc2e12037a9436c3847885e158d548e))
  :named refinement_kinding_Tm_refine_1dc2e12037a9436c3847885e158d548e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,28-54,47); use=FStar.Tactics.CanonMonoid.fst(50,28-54,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1dc2e12037a9436c3847885e158d548e @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.Tactics.CanonMonoid.fst(50,28-54,47); use=FStar.Tactics.CanonMonoid.fst(50,28-54,47)
      ;; def=FStar.Tactics.CanonMonoid.fst(50,28-54,47); use=FStar.Tactics.CanonMonoid.fst(50,28-54,47)
      (or
       ;; def=FStar.Tactics.CanonMonoid.fst(51,2-54,47); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
       (Valid
        ;; def=FStar.Tactics.CanonMonoid.fst(51,2-54,47); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
        (Prims.precedes
         @u2
         @u2
         (FStar.Algebra.Monoid.monoid @u2 @x3)
         (FStar.Algebra.Monoid.monoid @u2 x_77899e7ec15c030a413cc1e2990d57de_1)
         @x4
         x_e64be3e29318af90afd0cd402546a7b7_2))
       ;; def=FStar.Tactics.CanonMonoid.fst(50,28-54,47); use=FStar.Tactics.CanonMonoid.fst(50,28-54,47)
       (and
        ;; def=FStar.Tactics.CanonMonoid.fst(50,28-50,29); use=FStar.Tactics.CanonMonoid.fst(50,28-50,29)
        (Valid
         ;; def=FStar.Tactics.CanonMonoid.fst(50,28-50,29); use=FStar.Tactics.CanonMonoid.fst(50,28-50,29)
         (Prims.op_Equals_Equals_Equals
          @u2
          (FStar.Algebra.Monoid.monoid @u2 @x3)
          (FStar.Algebra.Monoid.monoid @u2 x_77899e7ec15c030a413cc1e2990d57de_1)
          @x4
          x_e64be3e29318af90afd0cd402546a7b7_2))
        ;; def=FStar.Tactics.CanonMonoid.fst(51,2-54,47); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
        (Valid
         ;; def=FStar.Tactics.CanonMonoid.fst(51,2-54,47); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 @x3)
          (Prims.list @u2 x_77899e7ec15c030a413cc1e2990d57de_1)
          @x1
          x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1dc2e12037a9436c3847885e158d548e @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1dc2e12037a9436c3847885e158d548e))
  :named refinement_interpretation_Tm_refine_1dc2e12037a9436c3847885e158d548e))
; haseq for Tm_refine_1dc2e12037a9436c3847885e158d548e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,28-54,47); use=FStar.Tactics.CanonMonoid.fst(50,28-54,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1dc2e12037a9436c3847885e158d548e @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_1dc2e12037a9436c3847885e158d548e @u0 @x1 @x2))))
    :qid haseqTm_refine_1dc2e12037a9436c3847885e158d548e))
  :named haseqTm_refine_1dc2e12037a9436c3847885e158d548e))
(declare-fun FStar.Tactics.CanonMonoid.mldenote (Universe Term Term Term) Term)

; m: monoid a -> xs: list a {m << m \/ m === m /\ xs << xs} -> a
(declare-fun Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c (Universe) Term)
; kinding_Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,19-54,47); use=FStar.Tactics.CanonMonoid.fst(50,21-54,47)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c))
  :named kinding_Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,19-54,47); use=FStar.Tactics.CanonMonoid.fst(50,21-54,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c @u2)))
    :qid FStar.Tactics.CanonMonoid_pre_typing_Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c))
  :named FStar.Tactics.CanonMonoid_pre_typing_Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c))
; interpretation_Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,19-54,47); use=FStar.Tactics.CanonMonoid.fst(50,21-54,47)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c @u1))
     (and
      ;; def=FStar.Tactics.CanonMonoid.fst(50,19-54,47); use=FStar.Tactics.CanonMonoid.fst(50,21-54,47)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.Monoid.monoid @u1 @x2))
          (HasType @x4 (Tm_refine_1dc2e12037a9436c3847885e158d548e @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x2))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.CanonMonoid.fst(50,19-54,47); use=FStar.Tactics.CanonMonoid.fst(50,21-54,47)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c.2))
      ;; def=FStar.Tactics.CanonMonoid.fst(50,19-54,47); use=FStar.Tactics.CanonMonoid.fst(50,21-54,47)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Algebra.Monoid.monoid @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c @u1)))
    :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c))
  :named FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c))
(declare-fun FStar.Tactics.CanonMonoid.mldenote@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,8-50,16); use=FStar.Tactics.CanonMonoid.fst(50,8-50,16)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.CanonMonoid.fst(50,8-50,16); use=FStar.Tactics.CanonMonoid.fst(50,8-50,16)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Tactics.CanonMonoid.mldenote@tok @u0) @x1) @x2) @x3)
       (FStar.Tactics.CanonMonoid.mldenote @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (FStar.Tactics.CanonMonoid.mldenote@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.Tactics.CanonMonoid.mldenote @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Tactics.CanonMonoid.mldenote.1))
    :pattern ((FStar.Tactics.CanonMonoid.mldenote@tok @u0))
    :qid token_correspondence_FStar.Tactics.CanonMonoid.mldenote))
  :named token_correspondence_FStar.Tactics.CanonMonoid.mldenote))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,8-50,16); use=FStar.Tactics.CanonMonoid.fst(50,8-50,16)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Tactics.CanonMonoid.mldenote@tok @u0)
     (Tm_arrow_1cf219b493fce7161b6ad6eeceb9d67c @u0))
    :pattern ((FStar.Tactics.CanonMonoid.mldenote@tok @u0))
    :qid function_token_typing_FStar.Tactics.CanonMonoid.mldenote))
  :named function_token_typing_FStar.Tactics.CanonMonoid.mldenote))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,8-50,16); use=FStar.Tactics.CanonMonoid.fst(50,8-50,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.Monoid.monoid @u0 @x1))
      (HasType @x3 (Tm_refine_1dc2e12037a9436c3847885e158d548e @u0 @x1 @x2)))
     (HasType (FStar.Tactics.CanonMonoid.mldenote @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Tactics.CanonMonoid.mldenote @u0 @x1 @x2 @x3))
    :qid typing_FStar.Tactics.CanonMonoid.mldenote))
  :named typing_FStar.Tactics.CanonMonoid.mldenote))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post a).
;   (forall (x: a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? xs) /\ ~(Cons? xs && Nil? xs.tl) /\ ~(Cons? xs) ==> Prims.l_False) /\
;   (~(Nil? xs) ==>
;     ~(Cons? xs && Nil? xs.tl) ==>
;     (forall (b: a) (b: Prims.list a). xs == b :: b ==> m << m \/ b << xs))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec mldenote’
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
       (HasType @x0 (Prims.pure_post uu___359 x_77899e7ec15c030a413cc1e2990d57de_1))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
      (and
       (implies
        ;; def=FStar.Tactics.CanonMonoid.fst(50,41-54,47); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
        (and
         ;; def=FStar.Tactics.CanonMonoid.fst(50,41-50,43); use=FStar.Tactics.CanonMonoid.fst(51,8-51,10)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(50,41-50,43); use=FStar.Tactics.CanonMonoid.fst(51,8-51,10)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___359
            x_77899e7ec15c030a413cc1e2990d57de_1
            x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3)))
         ;; def=FStar.Tactics.CanonMonoid.fst(51,2-54,47); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(51,2-54,47); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___359
             x_77899e7ec15c030a413cc1e2990d57de_1
             x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___359
             x_77899e7ec15c030a413cc1e2990d57de_1
             (Prims.__proj__Cons__item__tl
              uu___359
              x_77899e7ec15c030a413cc1e2990d57de_1
              x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3)))))
         ;; def=FStar.Tactics.CanonMonoid.fst(50,41-50,43); use=FStar.Tactics.CanonMonoid.fst(51,8-51,10)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(50,41-50,43); use=FStar.Tactics.CanonMonoid.fst(51,8-51,10)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___359
            x_77899e7ec15c030a413cc1e2990d57de_1
            x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,18-355,39); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
        (and
         ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(50,41-50,43); use=FStar.Tactics.CanonMonoid.fst(51,8-51,10)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___359
            x_77899e7ec15c030a413cc1e2990d57de_1
            x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3)))
         ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(51,2-54,47); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___359
             x_77899e7ec15c030a413cc1e2990d57de_1
             x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___359
             x_77899e7ec15c030a413cc1e2990d57de_1
             (Prims.__proj__Cons__item__tl
              uu___359
              x_77899e7ec15c030a413cc1e2990d57de_1
              x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3))))))
        ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_77899e7ec15c030a413cc1e2990d57de_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonMonoid.fst(51,2-54,47)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___359 x_77899e7ec15c030a413cc1e2990d57de_1))
               ;; def=FStar.Tactics.CanonMonoid.fst(50,41-54,10); use=FStar.Tactics.CanonMonoid.fst(51,8-54,10)
               (=
                x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3
                (Prims.Cons uu___359 x_77899e7ec15c030a413cc1e2990d57de_1 @x1 @x2)))
              ;; def=FStar.Tactics.CanonMonoid.fst(50,28-54,47); use=FStar.Tactics.CanonMonoid.fst(54,43-54,46)
              (or
               label_2
               ;; def=FStar.Tactics.CanonMonoid.fst(51,2-54,47); use=FStar.Tactics.CanonMonoid.fst(54,43-54,46)
               (Valid
                ;; def=FStar.Tactics.CanonMonoid.fst(51,2-54,47); use=FStar.Tactics.CanonMonoid.fst(54,43-54,46)
                (Prims.precedes
                 uu___359
                 uu___359
                 (FStar.Algebra.Monoid.monoid uu___359 x_77899e7ec15c030a413cc1e2990d57de_1)
                 (FStar.Algebra.Monoid.monoid uu___359 x_77899e7ec15c030a413cc1e2990d57de_1)
                 x_e64be3e29318af90afd0cd402546a7b7_2
                 x_e64be3e29318af90afd0cd402546a7b7_2))
               ;; def=FStar.Tactics.CanonMonoid.fst(51,2-54,47); use=FStar.Tactics.CanonMonoid.fst(54,43-54,46)
               (Valid
                ;; def=FStar.Tactics.CanonMonoid.fst(51,2-54,47); use=FStar.Tactics.CanonMonoid.fst(54,43-54,46)
                (Prims.precedes
                 uu___359
                 uu___359
                 (Prims.list uu___359 x_77899e7ec15c030a413cc1e2990d57de_1)
                 (Prims.list uu___359 x_77899e7ec15c030a413cc1e2990d57de_1)
                 @x2
                 x_025ed9d8a33ecf6c97b4cfbb4fc673c9_3))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.CanonMonoid.mldenote, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___328 () Universe)
; a : Type (Type)
(declare-fun x_713c11c437c85479b2051131e9a329d2_1 () Term)
; binder_x_713c11c437c85479b2051131e9a329d2_1
;;; Fact-ids: 
(assert
 (! (HasType x_713c11c437c85479b2051131e9a329d2_1 (Tm_type uu___328))
  :named binder_x_713c11c437c85479b2051131e9a329d2_1))
; e : FStar.Tactics.CanonMonoid.exp a (FStar.Tactics.CanonMonoid.exp a)
(declare-fun x_e67a9ca4a39a18b76b72921ff604d0de_2 () Term)
; binder_x_e67a9ca4a39a18b76b72921ff604d0de_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_e67a9ca4a39a18b76b72921ff604d0de_2
   (FStar.Tactics.CanonMonoid.exp uu___328 x_713c11c437c85479b2051131e9a329d2_1))
  :named binder_x_e67a9ca4a39a18b76b72921ff604d0de_2))
(declare-fun Tm_refine_43292c03383a4d356a7714c0fba80f92 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,27-60,41); use=FStar.Tactics.CanonMonoid.fst(56,27-60,41)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_43292c03383a4d356a7714c0fba80f92 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_43292c03383a4d356a7714c0fba80f92 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_43292c03383a4d356a7714c0fba80f92))
  :named refinement_kinding_Tm_refine_43292c03383a4d356a7714c0fba80f92))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,27-60,41); use=FStar.Tactics.CanonMonoid.fst(56,27-60,41)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_43292c03383a4d356a7714c0fba80f92 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Tactics.CanonMonoid.exp @u2 @x3))
      ;; def=FStar.Tactics.CanonMonoid.fst(57,2-60,41); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
      ;; def=FStar.Tactics.CanonMonoid.fst(57,2-60,41); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
      (Valid
       ;; def=FStar.Tactics.CanonMonoid.fst(57,2-60,41); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
       (Prims.precedes
        @u2
        @u2
        (FStar.Tactics.CanonMonoid.exp @u2 @x3)
        (FStar.Tactics.CanonMonoid.exp @u2 x_713c11c437c85479b2051131e9a329d2_1)
        @x1
        x_e67a9ca4a39a18b76b72921ff604d0de_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_43292c03383a4d356a7714c0fba80f92 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_43292c03383a4d356a7714c0fba80f92))
  :named refinement_interpretation_Tm_refine_43292c03383a4d356a7714c0fba80f92))
; haseq for Tm_refine_43292c03383a4d356a7714c0fba80f92
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,27-60,41); use=FStar.Tactics.CanonMonoid.fst(56,27-60,41)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_43292c03383a4d356a7714c0fba80f92 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Tactics.CanonMonoid.exp @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_43292c03383a4d356a7714c0fba80f92 @u0 @x1))))
    :qid haseqTm_refine_43292c03383a4d356a7714c0fba80f92))
  :named haseqTm_refine_43292c03383a4d356a7714c0fba80f92))
(declare-fun FStar.Tactics.CanonMonoid.flatten (Universe Term Term) Term)

; e: exp a {e << e} -> list a
(declare-fun Tm_arrow_72332096d1d819abc8a3055d24cde824 (Universe) Term)
; kinding_Tm_arrow_72332096d1d819abc8a3055d24cde824
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,20-60,41); use=FStar.Tactics.CanonMonoid.fst(56,20-60,41)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_72332096d1d819abc8a3055d24cde824 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_72332096d1d819abc8a3055d24cde824 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_72332096d1d819abc8a3055d24cde824))
  :named kinding_Tm_arrow_72332096d1d819abc8a3055d24cde824))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,20-60,41); use=FStar.Tactics.CanonMonoid.fst(56,20-60,41)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_72332096d1d819abc8a3055d24cde824 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_72332096d1d819abc8a3055d24cde824 @u2)))
    :qid FStar.Tactics.CanonMonoid_pre_typing_Tm_arrow_72332096d1d819abc8a3055d24cde824))
  :named FStar.Tactics.CanonMonoid_pre_typing_Tm_arrow_72332096d1d819abc8a3055d24cde824))
; interpretation_Tm_arrow_72332096d1d819abc8a3055d24cde824
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,20-60,41); use=FStar.Tactics.CanonMonoid.fst(56,20-60,41)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_72332096d1d819abc8a3055d24cde824 @u1))
     (and
      ;; def=FStar.Tactics.CanonMonoid.fst(56,20-60,41); use=FStar.Tactics.CanonMonoid.fst(56,20-60,41)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_refine_43292c03383a4d356a7714c0fba80f92 @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (Prims.list @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_72332096d1d819abc8a3055d24cde824.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.CanonMonoid.fst(56,20-60,41); use=FStar.Tactics.CanonMonoid.fst(56,20-60,41)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_72332096d1d819abc8a3055d24cde824.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_72332096d1d819abc8a3055d24cde824 @u1)))
    :qid FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_72332096d1d819abc8a3055d24cde824))
  :named FStar.Tactics.CanonMonoid_interpretation_Tm_arrow_72332096d1d819abc8a3055d24cde824))
(declare-fun FStar.Tactics.CanonMonoid.flatten@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,8-56,15); use=FStar.Tactics.CanonMonoid.fst(56,8-56,15)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.CanonMonoid.fst(56,8-56,15); use=FStar.Tactics.CanonMonoid.fst(56,8-56,15)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Tactics.CanonMonoid.flatten@tok @u0) @x1) @x2)
       (FStar.Tactics.CanonMonoid.flatten @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.Tactics.CanonMonoid.flatten@tok @u0) @x1) @x2))
      :pattern ((FStar.Tactics.CanonMonoid.flatten @u0 @x1 @x2))
      :qid token_correspondence_FStar.Tactics.CanonMonoid.flatten.1))
    :pattern ((FStar.Tactics.CanonMonoid.flatten@tok @u0))
    :qid token_correspondence_FStar.Tactics.CanonMonoid.flatten))
  :named token_correspondence_FStar.Tactics.CanonMonoid.flatten))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,8-56,15); use=FStar.Tactics.CanonMonoid.fst(56,8-56,15)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Tactics.CanonMonoid.flatten@tok @u0)
     (Tm_arrow_72332096d1d819abc8a3055d24cde824 @u0))
    :pattern ((FStar.Tactics.CanonMonoid.flatten@tok @u0))
    :qid function_token_typing_FStar.Tactics.CanonMonoid.flatten))
  :named function_token_typing_FStar.Tactics.CanonMonoid.flatten))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,8-56,15); use=FStar.Tactics.CanonMonoid.fst(56,8-56,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_43292c03383a4d356a7714c0fba80f92 @u0 @x1)))
     (HasType (FStar.Tactics.CanonMonoid.flatten @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.Tactics.CanonMonoid.flatten @u0 @x1 @x2))
    :qid typing_FStar.Tactics.CanonMonoid.flatten))
  :named typing_FStar.Tactics.CanonMonoid.flatten))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list a)).
;   (forall (x: Prims.list a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Unit? e) /\ ~(Var? e) /\ ~(Mult? e) ==> Prims.l_False) /\
;   (~(Unit? e) ==>
;     ~(Var? e) ==>
;     (forall (b: FStar.Tactics.CanonMonoid.exp a) (b: FStar.Tactics.CanonMonoid.exp a).
;         e == FStar.Tactics.CanonMonoid.Mult b b ==>
;         b << e /\
;         (forall (any_result: FStar.Tactics.CanonMonoid.exp a).
;             b == any_result ==>
;             (forall (any_result: Prims.list a).
;                 FStar.Tactics.CanonMonoid.flatten b == any_result ==> b << e))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec flatten’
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
        (Prims.pure_post uu___328 (Prims.list uu___328 x_713c11c437c85479b2051131e9a329d2_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
      (and
       (implies
        ;; def=FStar.Tactics.CanonMonoid.fst(56,27-56,28); use=FStar.Tactics.CanonMonoid.fst(57,8-57,9)
        (and
         ;; def=FStar.Tactics.CanonMonoid.fst(56,27-56,28); use=FStar.Tactics.CanonMonoid.fst(57,8-57,9)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(56,27-56,28); use=FStar.Tactics.CanonMonoid.fst(57,8-57,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Unit
            uu___328
            x_713c11c437c85479b2051131e9a329d2_1
            x_e67a9ca4a39a18b76b72921ff604d0de_2)))
         ;; def=FStar.Tactics.CanonMonoid.fst(56,27-56,28); use=FStar.Tactics.CanonMonoid.fst(57,8-57,9)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(56,27-56,28); use=FStar.Tactics.CanonMonoid.fst(57,8-57,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Var
            uu___328
            x_713c11c437c85479b2051131e9a329d2_1
            x_e67a9ca4a39a18b76b72921ff604d0de_2)))
         ;; def=FStar.Tactics.CanonMonoid.fst(56,27-56,28); use=FStar.Tactics.CanonMonoid.fst(57,8-57,9)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(56,27-56,28); use=FStar.Tactics.CanonMonoid.fst(57,8-57,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Mult
            uu___328
            x_713c11c437c85479b2051131e9a329d2_1
            x_e67a9ca4a39a18b76b72921ff604d0de_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,18-355,39); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
        (and
         ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(56,27-56,28); use=FStar.Tactics.CanonMonoid.fst(57,8-57,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Unit
            uu___328
            x_713c11c437c85479b2051131e9a329d2_1
            x_e67a9ca4a39a18b76b72921ff604d0de_2)))
         ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
         (not
          ;; def=FStar.Tactics.CanonMonoid.fst(56,27-56,28); use=FStar.Tactics.CanonMonoid.fst(57,8-57,9)
          (BoxBool_proj_0
           (FStar.Tactics.CanonMonoid.uu___is_Var
            uu___328
            x_713c11c437c85479b2051131e9a329d2_1
            x_e67a9ca4a39a18b76b72921ff604d0de_2))))
        ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
        (forall ((@x1 Term))
         (! (implies
           (HasType
            @x1
            (FStar.Tactics.CanonMonoid.exp uu___328 x_713c11c437c85479b2051131e9a329d2_1))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType
                @x2
                (FStar.Tactics.CanonMonoid.exp uu___328 x_713c11c437c85479b2051131e9a329d2_1))
               ;; def=FStar.Tactics.CanonMonoid.fst(56,27-60,14); use=FStar.Tactics.CanonMonoid.fst(57,8-60,14)
               (=
                x_e67a9ca4a39a18b76b72921ff604d0de_2
                (FStar.Tactics.CanonMonoid.Mult
                 uu___328
                 x_713c11c437c85479b2051131e9a329d2_1
                 @x1
                 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
              (and
               ;; def=FStar.Tactics.CanonMonoid.fst(57,2-60,41); use=FStar.Tactics.CanonMonoid.fst(60,26-60,28)
               (or
                label_2
                ;; def=FStar.Tactics.CanonMonoid.fst(57,2-60,41); use=FStar.Tactics.CanonMonoid.fst(60,26-60,28)
                (Valid
                 ;; def=FStar.Tactics.CanonMonoid.fst(57,2-60,41); use=FStar.Tactics.CanonMonoid.fst(60,26-60,28)
                 (Prims.precedes
                  uu___328
                  uu___328
                  (FStar.Tactics.CanonMonoid.exp uu___328 x_713c11c437c85479b2051131e9a329d2_1)
                  (FStar.Tactics.CanonMonoid.exp uu___328 x_713c11c437c85479b2051131e9a329d2_1)
                  @x1
                  x_e67a9ca4a39a18b76b72921ff604d0de_2)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (FStar.Tactics.CanonMonoid.exp uu___328 x_713c11c437c85479b2051131e9a329d2_1))
                   ;; def=FStar.Tactics.CanonMonoid.fst(56,27-60,11); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
                   (= @x1 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list uu___328 x_713c11c437c85479b2051131e9a329d2_1))
                      ;; def=FStar.List.Tot.Base.fst(124,10-124,11); use=FStar.Tactics.CanonMonoid.fst(57,2-60,41)
                      (=
                       (FStar.Tactics.CanonMonoid.flatten
                        uu___328
                        x_713c11c437c85479b2051131e9a329d2_1
                        @x1)
                       @x4))
                     ;; def=FStar.Tactics.CanonMonoid.fst(57,2-60,41); use=FStar.Tactics.CanonMonoid.fst(60,39-60,41)
                     (or
                      label_3
                      ;; def=FStar.Tactics.CanonMonoid.fst(57,2-60,41); use=FStar.Tactics.CanonMonoid.fst(60,39-60,41)
                      (Valid
                       ;; def=FStar.Tactics.CanonMonoid.fst(57,2-60,41); use=FStar.Tactics.CanonMonoid.fst(60,39-60,41)
                       (Prims.precedes
                        uu___328
                        uu___328
                        (FStar.Tactics.CanonMonoid.exp uu___328 x_713c11c437c85479b2051131e9a329d2_1)
                        (FStar.Tactics.CanonMonoid.exp uu___328 x_713c11c437c85479b2051131e9a329d2_1)
                        @x2
                        x_e67a9ca4a39a18b76b72921ff604d0de_2))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.CanonMonoid.flatten, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Algebra.Monoid.__proj__Monoid__item__mult (Universe Term Term) Term)
(declare-fun FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok (Universe) Term)
(declare-fun FStar.Algebra.Monoid.__proj__Monoid__item__unit (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.append (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.append.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.op_At (Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.op_At@tok (Universe) Term)
(declare-fun FStar.Tactics.CanonMonoid.mldenote (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented
 (Fuel Universe Term Term Term)
 Term)
; projectee: monoid m -> _: m -> _: m -> m
(declare-fun Tm_arrow_629a218f62a315d32bc29220d13cb23a (Universe) Term)
; l: Prims.list 'a -> acc: Prims.list 'a -> Prims.list 'a
(declare-fun Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 (Universe) Term)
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
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.mldenote; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,8-50,16); use=FStar.Tactics.CanonMonoid.fst(50,8-50,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.CanonMonoid.mldenote @u0 @x1 @x2 @x3)
     (FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.Tactics.CanonMonoid.mldenote @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented))
  :named @fuel_correspondence_FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.mldenote; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,8-50,16); use=FStar.Tactics.CanonMonoid.fst(50,8-50,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.Monoid.lift_monoid_option; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_091eddb27446e75ce9f87a7dd2a21a55))
  :named @kick_partial_app_091eddb27446e75ce9f87a7dd2a21a55))
; kick_partial_app
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.mdenote; Namespace FStar.Tactics.CanonMonoid
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_576e706be4f0efb3374a9403b84efd73))
  :named @kick_partial_app_576e706be4f0efb3374a9403b84efd73))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_5b88a697f33ed42183cff35a87b1a7ca))
  :named @kick_partial_app_5b88a697f33ed42183cff35a87b1a7ca))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_a61f8e59036a4aa4cdc97d790b9d6221))
  :named @kick_partial_app_a61f8e59036a4aa4cdc97d790b9d6221))
; kick_partial_app
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.mldenote; Namespace FStar.Tactics.CanonMonoid
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_ca0ac41560742736938f1e0170ba4692))
  :named @kick_partial_app_ca0ac41560742736938f1e0170ba4692))
; kick_partial_app
;;; Fact-ids: Name FStar.Tactics.V2.Derived.op_At; Namespace FStar.Tactics.V2.Derived
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.op_At@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_d846768c805ec64bea82a13212ce005f))
  :named @kick_partial_app_d846768c805ec64bea82a13212ce005f))
; interpretation_Tm_arrow_629a218f62a315d32bc29220d13cb23a
;;; Fact-ids: Name FStar.Algebra.Monoid.__proj__Monoid__item__mult; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(39,13-40,10); use=FStar.Algebra.Monoid.fst(39,13-40,10)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_629a218f62a315d32bc29220d13cb23a @u1))
     (and
      ;; def=FStar.Algebra.Monoid.fst(39,13-40,10); use=FStar.Algebra.Monoid.fst(39,13-40,10)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Algebra.Monoid.monoid @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_629a218f62a315d32bc29220d13cb23a.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.Monoid.fst(39,13-40,10); use=FStar.Algebra.Monoid.fst(39,13-40,10)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_629a218f62a315d32bc29220d13cb23a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_629a218f62a315d32bc29220d13cb23a @u1)))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_629a218f62a315d32bc29220d13cb23a))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_629a218f62a315d32bc29220d13cb23a))
; interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Prims.list @u1 @x2))
          (HasType @x4 (Prims.list @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) (Prims.list @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17.2))
      ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
; Equation for FStar.List.Tot.Base.op_At
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3) (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid equation_FStar.List.Tot.Base.op_At))
  :named equation_FStar.List.Tot.Base.op_At))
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
; Equation for fuel-instrumented recursive function: FStar.Tactics.CanonMonoid.mldenote
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.mldenote; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,8-50,16); use=FStar.Tactics.CanonMonoid.fst(50,8-50,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Algebra.Monoid.monoid @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        (FStar.Algebra.Monoid.__proj__Monoid__item__unit @u1 @x2 @x3)
        (ite
         (and (is-Prims.Cons @lb5) (is-Prims.Nil (Prims.Cons_@tl @lb5)))
         (Prims.Cons_@hd @lb5)
         (ite
          (is-Prims.Cons @lb5)
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u1) @x2) @x3)
            (Prims.Cons_@hd @lb5))
           (FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented
            @u0
            @u1
            @x2
            @x3
            (Prims.Cons_@tl @lb5)))
          Tm_unit))))))
    :weight 0
    :pattern ((FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented))
  :named equation_with_fuel_FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented))
; function token typing
;;; Fact-ids: Name FStar.Algebra.Monoid.__proj__Monoid__item__mult; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(42,4-42,8); use=FStar.Algebra.Monoid.fst(42,4-42,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0)
     (Tm_arrow_629a218f62a315d32bc29220d13cb23a @u0))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0))
    :qid function_token_typing_FStar.Algebra.Monoid.__proj__Monoid__item__mult))
  :named function_token_typing_FStar.Algebra.Monoid.__proj__Monoid__item__mult))
; function token typing
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.op_At@tok @u0) (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u0))
    :pattern ((FStar.List.Tot.Base.op_At@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.op_At))
  :named function_token_typing_FStar.List.Tot.Base.op_At))
; kinding_Tm_arrow_629a218f62a315d32bc29220d13cb23a
;;; Fact-ids: Name FStar.Algebra.Monoid.__proj__Monoid__item__mult; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(39,13-40,10); use=FStar.Algebra.Monoid.fst(39,13-40,10)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_629a218f62a315d32bc29220d13cb23a @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_629a218f62a315d32bc29220d13cb23a @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_629a218f62a315d32bc29220d13cb23a))
  :named kinding_Tm_arrow_629a218f62a315d32bc29220d13cb23a))
; kinding_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
  :named kinding_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
; Lemma: FStar.List.Tot.Properties.append_l_nil
;;; Fact-ids: Name FStar.List.Tot.Properties.append_l_nil; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     ;; def=FStar.List.Tot.Properties.fsti(123,17-123,28); use=FStar.List.Tot.Properties.fsti(123,17-123,28)
     (= (FStar.List.Tot.Base.op_At @u0 @x1 @x2 (Prims.Nil @u0 @x1)) @x2))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 (Prims.Nil @u0 @x1)))
    :qid lemma_FStar.List.Tot.Properties.append_l_nil))
  :named lemma_FStar.List.Tot.Properties.append_l_nil))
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
;;; Fact-ids: Name FStar.Algebra.Monoid.__proj__Monoid__item__mult; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(42,4-42,8); use=FStar.Algebra.Monoid.fst(42,4-42,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (FStar.Algebra.Monoid.Monoid_@mult @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid proj_equation_FStar.Algebra.Monoid.Monoid_@mult))
  :named proj_equation_FStar.Algebra.Monoid.Monoid_@mult))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.Monoid.__proj__Monoid__item__unit; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(41,4-41,8); use=FStar.Algebra.Monoid.fst(41,4-41,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__unit @u0 @x1 @x2)
     (FStar.Algebra.Monoid.Monoid_@unit @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__unit @u0 @x1 @x2))
    :qid proj_equation_FStar.Algebra.Monoid.Monoid_@unit))
  :named proj_equation_FStar.Algebra.Monoid.Monoid_@unit))
; Name-token correspondence
;;; Fact-ids: Name FStar.Algebra.Monoid.__proj__Monoid__item__mult; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(42,4-42,8); use=FStar.Algebra.Monoid.fst(42,4-42,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.Monoid.fst(42,4-42,8); use=FStar.Algebra.Monoid.fst(42,4-42,8)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2)
       (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
      :pattern
       ((ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
      :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
      :qid token_correspondence_FStar.Algebra.Monoid.__proj__Monoid__item__mult.1))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0))
    :qid token_correspondence_FStar.Algebra.Monoid.__proj__Monoid__item__mult))
  :named token_correspondence_FStar.Algebra.Monoid.__proj__Monoid__item__mult))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.op_At@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.op_At@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.op_At.1))
    :pattern ((FStar.List.Tot.Base.op_At@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.op_At))
  :named token_correspondence_FStar.List.Tot.Base.op_At))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.mldenote; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,8-50,16); use=FStar.Tactics.CanonMonoid.fst(50,8-50,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Algebra.Monoid.monoid @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType (FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented))
  :named token_correspondence_FStar.Tactics.CanonMonoid.mldenote.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.__proj__Monoid__item__mult; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(42,4-42,8); use=FStar.Algebra.Monoid.fst(42,4-42,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.Monoid.monoid @u0 @x1)))
     (HasType
      (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
      (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid typing_FStar.Algebra.Monoid.__proj__Monoid__item__mult))
  :named typing_FStar.Algebra.Monoid.__proj__Monoid__item__mult))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.__proj__Monoid__item__unit; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(41,4-41,8); use=FStar.Algebra.Monoid.fst(41,4-41,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.Monoid.monoid @u0 @x1)))
     (HasType (FStar.Algebra.Monoid.__proj__Monoid__item__unit @u0 @x1 @x2) @x1))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__unit @u0 @x1 @x2))
    :qid typing_FStar.Algebra.Monoid.__proj__Monoid__item__unit))
  :named typing_FStar.Algebra.Monoid.__proj__Monoid__item__unit))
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
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.op_At))
  :named typing_FStar.List.Tot.Base.op_At))
; free var typing
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.mldenote; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(50,8-50,16); use=FStar.Tactics.CanonMonoid.fst(50,8-50,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.Monoid.monoid @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.Tactics.CanonMonoid.mldenote @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Tactics.CanonMonoid.mldenote @u0 @x1 @x2 @x3))
    :qid typing_FStar.Tactics.CanonMonoid.mldenote))
  :named typing_FStar.Tactics.CanonMonoid.mldenote))
(push) ;; push{1
; universe local constant
(declare-fun uu___947 () Universe)
; a : Type (Type)
(declare-fun x_5b894582ce056570c700739a10573c13_1 () Term)
; binder_x_5b894582ce056570c700739a10573c13_1
;;; Fact-ids: 
(assert
 (! (HasType x_5b894582ce056570c700739a10573c13_1 (Tm_type uu___947))
  :named binder_x_5b894582ce056570c700739a10573c13_1))
; m : FStar.Algebra.Monoid.monoid a (FStar.Algebra.Monoid.monoid a)
(declare-fun x_19f8c625d9715a4818f89c082fd6d8f0_2 () Term)
; binder_x_19f8c625d9715a4818f89c082fd6d8f0_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_19f8c625d9715a4818f89c082fd6d8f0_2
   (FStar.Algebra.Monoid.monoid uu___947 x_5b894582ce056570c700739a10573c13_1))
  :named binder_x_19f8c625d9715a4818f89c082fd6d8f0_2))
; ml1 : Prims.list a (Prims.list a)
(declare-fun x_2064874a427d83c67b5358917b125afc_3 () Term)
; binder_x_2064874a427d83c67b5358917b125afc_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_2064874a427d83c67b5358917b125afc_3
   (Prims.list uu___947 x_5b894582ce056570c700739a10573c13_1))
  :named binder_x_2064874a427d83c67b5358917b125afc_3))
; ml2 : Prims.list a (Prims.list a)
(declare-fun x_2064874a427d83c67b5358917b125afc_4 () Term)
; binder_x_2064874a427d83c67b5358917b125afc_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_2064874a427d83c67b5358917b125afc_4
   (Prims.list uu___947 x_5b894582ce056570c700739a10573c13_1))
  :named binder_x_2064874a427d83c67b5358917b125afc_4))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.CanonMonoid.flatten_correct_aux (Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.CanonMonoid.flatten_correct_aux@tok (Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_e61754929333b0b4560ed92749d9c2ac))
  :named @kick_partial_app_e61754929333b0b4560ed92749d9c2ac))

; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       FStar.Tactics.CanonMonoid.mldenote m (ml1 @ ml2) ==
;       m.mult (FStar.Tactics.CanonMonoid.mldenote m ml1) (FStar.Tactics.CanonMonoid.mldenote m ml2) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? ml1) /\ ~(Cons? ml1) ==> Prims.l_False) /\
;       (ml1 == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? ml1) ==>
;         (forall (b: a) (b: Prims.list a).
;             ml1 == b :: b ==>
;             (m << m \/ (b << ml1 \/ b === ml1 /\ ml2 << ml2)) /\
;             (forall (any_result: Prims.list a).
;                 ml2 == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.Tactics.CanonMonoid.mldenote m (b @ ml2) ==
;                     m.mult (FStar.Tactics.CanonMonoid.mldenote m b)
;                       (FStar.Tactics.CanonMonoid.mldenote m ml2) ==>
;                     k pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec flatten_correct_aux’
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
   ;; def=FStar.Tactics.CanonMonoid.fst(69,2-71,45); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Tactics.CanonMonoid.fst(67,8-68,67); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
           (or
            label_2
            ;; def=FStar.Tactics.CanonMonoid.fst(67,8-68,67); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
            (=
             (FStar.Tactics.CanonMonoid.mldenote
              uu___947
              x_5b894582ce056570c700739a10573c13_1
              x_19f8c625d9715a4818f89c082fd6d8f0_2
              (FStar.List.Tot.Base.op_At
               uu___947
               x_5b894582ce056570c700739a10573c13_1
               x_2064874a427d83c67b5358917b125afc_3
               x_2064874a427d83c67b5358917b125afc_4))
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok uu___947)
                 x_5b894582ce056570c700739a10573c13_1)
                x_19f8c625d9715a4818f89c082fd6d8f0_2)
               (FStar.Tactics.CanonMonoid.mldenote
                uu___947
                x_5b894582ce056570c700739a10573c13_1
                x_19f8c625d9715a4818f89c082fd6d8f0_2
                x_2064874a427d83c67b5358917b125afc_3))
              (FStar.Tactics.CanonMonoid.mldenote
               uu___947
               x_5b894582ce056570c700739a10573c13_1
               x_19f8c625d9715a4818f89c082fd6d8f0_2
               x_2064874a427d83c67b5358917b125afc_4)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
         (and
          (implies
           ;; def=FStar.Tactics.CanonMonoid.fst(66,51-66,54); use=FStar.Tactics.CanonMonoid.fst(69,8-69,11)
           (and
            ;; def=FStar.Tactics.CanonMonoid.fst(66,51-66,54); use=FStar.Tactics.CanonMonoid.fst(69,8-69,11)
            (not
             ;; def=FStar.Tactics.CanonMonoid.fst(66,51-66,54); use=FStar.Tactics.CanonMonoid.fst(69,8-69,11)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___947
               x_5b894582ce056570c700739a10573c13_1
               x_2064874a427d83c67b5358917b125afc_3)))
            ;; def=FStar.Tactics.CanonMonoid.fst(66,51-66,54); use=FStar.Tactics.CanonMonoid.fst(69,8-69,11)
            (not
             ;; def=FStar.Tactics.CanonMonoid.fst(66,51-66,54); use=FStar.Tactics.CanonMonoid.fst(69,8-69,11)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___947
               x_5b894582ce056570c700739a10573c13_1
               x_2064874a427d83c67b5358917b125afc_3))))
           label_3)
          (implies
           ;; def=FStar.Tactics.CanonMonoid.fst(66,51-70,6); use=FStar.Tactics.CanonMonoid.fst(69,8-70,6)
           (=
            x_2064874a427d83c67b5358917b125afc_3
            (Prims.Nil uu___947 x_5b894582ce056570c700739a10573c13_1))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
           (not
            ;; def=FStar.Tactics.CanonMonoid.fst(66,51-66,54); use=FStar.Tactics.CanonMonoid.fst(69,8-69,11)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___947
              x_5b894582ce056570c700739a10573c13_1
              x_2064874a427d83c67b5358917b125afc_3)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_5b894582ce056570c700739a10573c13_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___947 x_5b894582ce056570c700739a10573c13_1))
                  ;; def=FStar.Tactics.CanonMonoid.fst(66,51-71,11); use=FStar.Tactics.CanonMonoid.fst(69,8-71,11)
                  (=
                   x_2064874a427d83c67b5358917b125afc_3
                   (Prims.Cons uu___947 x_5b894582ce056570c700739a10573c13_1 @x2 @x3)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
                 (and
                  ;; def=FStar.Tactics.CanonMonoid.fst(66,39-71,45); use=FStar.Tactics.CanonMonoid.fst(71,42-71,45)
                  (or
                   label_4
                   ;; def=FStar.Tactics.CanonMonoid.fst(69,2-71,45); use=FStar.Tactics.CanonMonoid.fst(71,42-71,45)
                   (Valid
                    ;; def=FStar.Tactics.CanonMonoid.fst(69,2-71,45); use=FStar.Tactics.CanonMonoid.fst(71,42-71,45)
                    (Prims.precedes
                     uu___947
                     uu___947
                     (FStar.Algebra.Monoid.monoid uu___947 x_5b894582ce056570c700739a10573c13_1)
                     (FStar.Algebra.Monoid.monoid uu___947 x_5b894582ce056570c700739a10573c13_1)
                     x_19f8c625d9715a4818f89c082fd6d8f0_2
                     x_19f8c625d9715a4818f89c082fd6d8f0_2))
                   ;; def=FStar.Tactics.CanonMonoid.fst(69,2-71,45); use=FStar.Tactics.CanonMonoid.fst(71,42-71,45)
                   (Valid
                    ;; def=FStar.Tactics.CanonMonoid.fst(69,2-71,45); use=FStar.Tactics.CanonMonoid.fst(71,42-71,45)
                    (Prims.precedes
                     uu___947
                     uu___947
                     (Prims.list uu___947 x_5b894582ce056570c700739a10573c13_1)
                     (Prims.list uu___947 x_5b894582ce056570c700739a10573c13_1)
                     @x3
                     x_2064874a427d83c67b5358917b125afc_3))
                   ;; def=FStar.Tactics.CanonMonoid.fst(66,51-71,45); use=FStar.Tactics.CanonMonoid.fst(71,42-71,45)
                   (and
                    ;; def=FStar.Tactics.CanonMonoid.fst(66,51-66,54); use=FStar.Tactics.CanonMonoid.fst(71,42-71,45)
                    (Valid
                     ;; def=FStar.Tactics.CanonMonoid.fst(66,51-66,54); use=FStar.Tactics.CanonMonoid.fst(71,42-71,45)
                     (Prims.op_Equals_Equals_Equals
                      uu___947
                      (Prims.list uu___947 x_5b894582ce056570c700739a10573c13_1)
                      (Prims.list uu___947 x_5b894582ce056570c700739a10573c13_1)
                      @x3
                      x_2064874a427d83c67b5358917b125afc_3))
                    ;; def=FStar.Tactics.CanonMonoid.fst(69,2-71,45); use=FStar.Tactics.CanonMonoid.fst(71,42-71,45)
                    (Valid
                     ;; def=FStar.Tactics.CanonMonoid.fst(69,2-71,45); use=FStar.Tactics.CanonMonoid.fst(71,42-71,45)
                     (Prims.precedes
                      uu___947
                      uu___947
                      (Prims.list uu___947 x_5b894582ce056570c700739a10573c13_1)
                      (Prims.list uu___947 x_5b894582ce056570c700739a10573c13_1)
                      x_2064874a427d83c67b5358917b125afc_4
                      x_2064874a427d83c67b5358917b125afc_4))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list uu___947 x_5b894582ce056570c700739a10573c13_1))
                      ;; def=FStar.Tactics.CanonMonoid.fst(66,55-66,58); use=FStar.Tactics.CanonMonoid.fst(69,2-71,45)
                      (= x_2064874a427d83c67b5358917b125afc_4 @x4))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonMonoid.fst(71,15-71,34)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.unit)
                         ;; def=FStar.Tactics.CanonMonoid.fst(67,8-68,67); use=FStar.Tactics.CanonMonoid.fst(71,15-71,34)
                         (=
                          (FStar.Tactics.CanonMonoid.mldenote
                           uu___947
                           x_5b894582ce056570c700739a10573c13_1
                           x_19f8c625d9715a4818f89c082fd6d8f0_2
                           (FStar.List.Tot.Base.op_At
                            uu___947
                            x_5b894582ce056570c700739a10573c13_1
                            @x3
                            x_2064874a427d83c67b5358917b125afc_4))
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok uu___947)
                              x_5b894582ce056570c700739a10573c13_1)
                             x_19f8c625d9715a4818f89c082fd6d8f0_2)
                            (FStar.Tactics.CanonMonoid.mldenote
                             uu___947
                             x_5b894582ce056570c700739a10573c13_1
                             x_19f8c625d9715a4818f89c082fd6d8f0_2
                             @x3))
                           (FStar.Tactics.CanonMonoid.mldenote
                            uu___947
                            x_5b894582ce056570c700739a10573c13_1
                            x_19f8c625d9715a4818f89c082fd6d8f0_2
                            x_2064874a427d83c67b5358917b125afc_4))))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonMonoid.fst(71,15-71,34)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonMonoid.fst(71,15-71,34)
                         (ApplyTT @x1 @x5)))
                       :qid @query.8)))
                    :qid @query.7))))
                :qid @query.6)))
             :qid @query.5)))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.CanonMonoid.flatten_correct_aux, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.CanonMonoid.flatten (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Tactics.CanonMonoid.flatten.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun FStar.Tactics.CanonMonoid.mdenote (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented (Fuel Universe Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.flatten; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,8-56,15); use=FStar.Tactics.CanonMonoid.fst(56,8-56,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.CanonMonoid.flatten @u0 @x1 @x2)
     (FStar.Tactics.CanonMonoid.flatten.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((FStar.Tactics.CanonMonoid.flatten @u0 @x1 @x2))
    :qid @fuel_correspondence_FStar.Tactics.CanonMonoid.flatten.fuel_instrumented))
  :named @fuel_correspondence_FStar.Tactics.CanonMonoid.flatten.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.mdenote; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,8-44,15); use=FStar.Tactics.CanonMonoid.fst(44,8-44,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.CanonMonoid.mdenote @u0 @x1 @x2 @x3)
     (FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.Tactics.CanonMonoid.mdenote @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented))
  :named @fuel_correspondence_FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.flatten; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,8-56,15); use=FStar.Tactics.CanonMonoid.fst(56,8-56,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.CanonMonoid.flatten.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (FStar.Tactics.CanonMonoid.flatten.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((FStar.Tactics.CanonMonoid.flatten.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.Tactics.CanonMonoid.flatten.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Tactics.CanonMonoid.flatten.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.mdenote; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,8-44,15); use=FStar.Tactics.CanonMonoid.fst(44,8-44,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.Tactics.CanonMonoid.flatten
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.flatten; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,8-56,15); use=FStar.Tactics.CanonMonoid.fst(56,8-56,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
     (=
      (FStar.Tactics.CanonMonoid.flatten.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-FStar.Tactics.CanonMonoid.Unit @lb4)
        (Prims.Nil @u1 @x2)
        (ite
         (is-FStar.Tactics.CanonMonoid.Var @lb4)
         (Prims.Cons @u1 @x2 (FStar.Tactics.CanonMonoid.Var_@_0 @lb4) (Prims.Nil @u1 @x2))
         (ite
          (is-FStar.Tactics.CanonMonoid.Mult @lb4)
          (FStar.List.Tot.Base.op_At
           @u1
           @x2
           (FStar.Tactics.CanonMonoid.flatten.fuel_instrumented
            @u0
            @u1
            @x2
            (FStar.Tactics.CanonMonoid.Mult_@_0 @lb4))
           (FStar.Tactics.CanonMonoid.flatten.fuel_instrumented
            @u0
            @u1
            @x2
            (FStar.Tactics.CanonMonoid.Mult_@_1 @lb4)))
          Tm_unit))))))
    :weight 0
    :pattern ((FStar.Tactics.CanonMonoid.flatten.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_FStar.Tactics.CanonMonoid.flatten.fuel_instrumented))
  :named equation_with_fuel_FStar.Tactics.CanonMonoid.flatten.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.Tactics.CanonMonoid.mdenote
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.mdenote; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,8-44,15); use=FStar.Tactics.CanonMonoid.fst(44,8-44,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Algebra.Monoid.monoid @u1 @x2))
      (HasType @x4 (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
     (=
      (FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-FStar.Tactics.CanonMonoid.Unit @lb5)
        (FStar.Algebra.Monoid.__proj__Monoid__item__unit @u1 @x2 @x3)
        (ite
         (is-FStar.Tactics.CanonMonoid.Var @lb5)
         (FStar.Tactics.CanonMonoid.Var_@_0 @lb5)
         (ite
          (is-FStar.Tactics.CanonMonoid.Mult @lb5)
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u1) @x2) @x3)
            (FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented
             @u0
             @u1
             @x2
             @x3
             (FStar.Tactics.CanonMonoid.Mult_@_0 @lb5)))
           (FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented
            @u0
            @u1
            @x2
            @x3
            (FStar.Tactics.CanonMonoid.Mult_@_1 @lb5)))
          Tm_unit))))))
    :weight 0
    :pattern ((FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented))
  :named equation_with_fuel_FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.flatten; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,8-56,15); use=FStar.Tactics.CanonMonoid.fst(56,8-56,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
     (HasType
      (FStar.Tactics.CanonMonoid.flatten.fuel_instrumented @u0 @u1 @x2 @x3)
      (Prims.list @u1 @x2)))
    :pattern ((FStar.Tactics.CanonMonoid.flatten.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Tactics.CanonMonoid.flatten.fuel_instrumented))
  :named token_correspondence_FStar.Tactics.CanonMonoid.flatten.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.mdenote; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,8-44,15); use=FStar.Tactics.CanonMonoid.fst(44,8-44,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Algebra.Monoid.monoid @u1 @x2))
      (HasType @x4 (FStar.Tactics.CanonMonoid.exp @u1 @x2)))
     (HasType (FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented))
  :named token_correspondence_FStar.Tactics.CanonMonoid.mdenote.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.flatten; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(56,8-56,15); use=FStar.Tactics.CanonMonoid.fst(56,8-56,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Tactics.CanonMonoid.exp @u0 @x1)))
     (HasType (FStar.Tactics.CanonMonoid.flatten @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.Tactics.CanonMonoid.flatten @u0 @x1 @x2))
    :qid typing_FStar.Tactics.CanonMonoid.flatten))
  :named typing_FStar.Tactics.CanonMonoid.flatten))
; free var typing
;;; Fact-ids: Name FStar.Tactics.CanonMonoid.mdenote; Namespace FStar.Tactics.CanonMonoid
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(44,8-44,15); use=FStar.Tactics.CanonMonoid.fst(44,8-44,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.Monoid.monoid @u0 @x1))
      (HasType @x3 (FStar.Tactics.CanonMonoid.exp @u0 @x1)))
     (HasType (FStar.Tactics.CanonMonoid.mdenote @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Tactics.CanonMonoid.mdenote @u0 @x1 @x2 @x3))
    :qid typing_FStar.Tactics.CanonMonoid.mdenote))
  :named typing_FStar.Tactics.CanonMonoid.mdenote))
(push) ;; push{1
; universe local constant
(declare-fun uu___864 () Universe)
; a : Type (Type)
(declare-fun x_f5043e53ed26c6f578a4573d7d9f6bc3_1 () Term)
; binder_x_f5043e53ed26c6f578a4573d7d9f6bc3_1
;;; Fact-ids: 
(assert
 (! (HasType x_f5043e53ed26c6f578a4573d7d9f6bc3_1 (Tm_type uu___864))
  :named binder_x_f5043e53ed26c6f578a4573d7d9f6bc3_1))
; m : FStar.Algebra.Monoid.monoid a (FStar.Algebra.Monoid.monoid a)
(declare-fun x_456dd88b2de268cf4674252a4c4c74dc_2 () Term)
; binder_x_456dd88b2de268cf4674252a4c4c74dc_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_456dd88b2de268cf4674252a4c4c74dc_2
   (FStar.Algebra.Monoid.monoid uu___864 x_f5043e53ed26c6f578a4573d7d9f6bc3_1))
  :named binder_x_456dd88b2de268cf4674252a4c4c74dc_2))
; e : FStar.Tactics.CanonMonoid.exp a (FStar.Tactics.CanonMonoid.exp a)
(declare-fun x_92c487fbb65d9cecc3eee727f35b4447_3 () Term)
; binder_x_92c487fbb65d9cecc3eee727f35b4447_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_92c487fbb65d9cecc3eee727f35b4447_3
   (FStar.Tactics.CanonMonoid.exp uu___864 x_f5043e53ed26c6f578a4573d7d9f6bc3_1))
  :named binder_x_92c487fbb65d9cecc3eee727f35b4447_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Tactics.CanonMonoid.flatten_correct (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Tactics.CanonMonoid.flatten_correct@tok (Universe) Term)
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
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_2c9805bf93bcfb4879c93b9a92033104))
  :named @kick_partial_app_2c9805bf93bcfb4879c93b9a92033104))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       FStar.Tactics.CanonMonoid.mdenote m e ==
;       FStar.Tactics.CanonMonoid.mldenote m (FStar.Tactics.CanonMonoid.flatten e) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Unit? e) /\ ~(Var? e) /\ ~(Mult? e) ==> Prims.l_False) /\
;       (e == FStar.Tactics.CanonMonoid.Unit ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Unit? e) ==>
;         (forall (b: a).
;             e == FStar.Tactics.CanonMonoid.Var b ==> (forall (any_result: Prims.unit). k any_result)
;         ) /\
;         (~(Var? e) ==>
;           (forall (b: FStar.Tactics.CanonMonoid.exp a) (b: FStar.Tactics.CanonMonoid.exp a).
;               e == FStar.Tactics.CanonMonoid.Mult b b ==>
;               (forall (pure_result: Prims.unit).
;                   FStar.Tactics.CanonMonoid.mldenote m
;                     (FStar.Tactics.CanonMonoid.flatten b @ FStar.Tactics.CanonMonoid.flatten b) ==
;                   m.mult (FStar.Tactics.CanonMonoid.mldenote m (FStar.Tactics.CanonMonoid.flatten b)
;                     )
;                     (FStar.Tactics.CanonMonoid.mldenote m (FStar.Tactics.CanonMonoid.flatten b)) ==>
;                   (m << m \/ b << e) /\
;                   (forall (any_result: FStar.Tactics.CanonMonoid.exp a).
;                       b == any_result ==>
;                       (forall (pure_result: Prims.unit).
;                           FStar.Tactics.CanonMonoid.mdenote m b ==
;                           FStar.Tactics.CanonMonoid.mldenote m (FStar.Tactics.CanonMonoid.flatten b) ==>
;                           (m << m \/ b << e) /\
;                           (forall (any_result: FStar.Tactics.CanonMonoid.exp a).
;                               b == any_result ==>
;                               (forall (pure_result: Prims.unit).
;                                   FStar.Tactics.CanonMonoid.mdenote m b ==
;                                   FStar.Tactics.CanonMonoid.mldenote m
;                                     (FStar.Tactics.CanonMonoid.flatten b) ==>
;                                   k pure_result)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec flatten_correct’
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
   ;; def=FStar.Tactics.CanonMonoid.fst(75,2-78,60); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Tactics.CanonMonoid.fst(74,10-74,49); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
           (or
            label_2
            ;; def=FStar.Tactics.CanonMonoid.fst(74,10-74,49); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
            (=
             (FStar.Tactics.CanonMonoid.mdenote
              uu___864
              x_f5043e53ed26c6f578a4573d7d9f6bc3_1
              x_456dd88b2de268cf4674252a4c4c74dc_2
              x_92c487fbb65d9cecc3eee727f35b4447_3)
             (FStar.Tactics.CanonMonoid.mldenote
              uu___864
              x_f5043e53ed26c6f578a4573d7d9f6bc3_1
              x_456dd88b2de268cf4674252a4c4c74dc_2
              (FStar.Tactics.CanonMonoid.flatten
               uu___864
               x_f5043e53ed26c6f578a4573d7d9f6bc3_1
               x_92c487fbb65d9cecc3eee727f35b4447_3)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
         (and
          (implies
           ;; def=FStar.Tactics.CanonMonoid.fst(73,48-73,49); use=FStar.Tactics.CanonMonoid.fst(75,8-75,9)
           (and
            ;; def=FStar.Tactics.CanonMonoid.fst(73,48-73,49); use=FStar.Tactics.CanonMonoid.fst(75,8-75,9)
            (not
             ;; def=FStar.Tactics.CanonMonoid.fst(73,48-73,49); use=FStar.Tactics.CanonMonoid.fst(75,8-75,9)
             (BoxBool_proj_0
              (FStar.Tactics.CanonMonoid.uu___is_Unit
               uu___864
               x_f5043e53ed26c6f578a4573d7d9f6bc3_1
               x_92c487fbb65d9cecc3eee727f35b4447_3)))
            ;; def=FStar.Tactics.CanonMonoid.fst(73,48-73,49); use=FStar.Tactics.CanonMonoid.fst(75,8-75,9)
            (not
             ;; def=FStar.Tactics.CanonMonoid.fst(73,48-73,49); use=FStar.Tactics.CanonMonoid.fst(75,8-75,9)
             (BoxBool_proj_0
              (FStar.Tactics.CanonMonoid.uu___is_Var
               uu___864
               x_f5043e53ed26c6f578a4573d7d9f6bc3_1
               x_92c487fbb65d9cecc3eee727f35b4447_3)))
            ;; def=FStar.Tactics.CanonMonoid.fst(73,48-73,49); use=FStar.Tactics.CanonMonoid.fst(75,8-75,9)
            (not
             ;; def=FStar.Tactics.CanonMonoid.fst(73,48-73,49); use=FStar.Tactics.CanonMonoid.fst(75,8-75,9)
             (BoxBool_proj_0
              (FStar.Tactics.CanonMonoid.uu___is_Mult
               uu___864
               x_f5043e53ed26c6f578a4573d7d9f6bc3_1
               x_92c487fbb65d9cecc3eee727f35b4447_3))))
           label_3)
          (implies
           ;; def=FStar.Tactics.CanonMonoid.fst(73,48-76,8); use=FStar.Tactics.CanonMonoid.fst(75,8-76,8)
           (=
            x_92c487fbb65d9cecc3eee727f35b4447_3
            (FStar.Tactics.CanonMonoid.Unit uu___864 x_f5043e53ed26c6f578a4573d7d9f6bc3_1))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
           (not
            ;; def=FStar.Tactics.CanonMonoid.fst(73,48-73,49); use=FStar.Tactics.CanonMonoid.fst(75,8-75,9)
            (BoxBool_proj_0
             (FStar.Tactics.CanonMonoid.uu___is_Unit
              uu___864
              x_f5043e53ed26c6f578a4573d7d9f6bc3_1
              x_92c487fbb65d9cecc3eee727f35b4447_3)))
           ;; def=Prims.fst(355,2-355,39); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
           (and
            ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 x_f5043e53ed26c6f578a4573d7d9f6bc3_1)
                ;; def=FStar.Tactics.CanonMonoid.fst(73,48-76,16); use=FStar.Tactics.CanonMonoid.fst(75,8-76,16)
                (=
                 x_92c487fbb65d9cecc3eee727f35b4447_3
                 (FStar.Tactics.CanonMonoid.Var uu___864 x_f5043e53ed26c6f578a4573d7d9f6bc3_1 @x2)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 Prims.unit)
                  ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
                  (Valid
                   ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
                   (ApplyTT @x1 @x3)))
                 :qid @query.6)))
              :qid @query.5))
            (implies
             ;; def=Prims.fst(355,19-355,21); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
             (not
              ;; def=FStar.Tactics.CanonMonoid.fst(73,48-73,49); use=FStar.Tactics.CanonMonoid.fst(75,8-75,9)
              (BoxBool_proj_0
               (FStar.Tactics.CanonMonoid.uu___is_Var
                uu___864
                x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                x_92c487fbb65d9cecc3eee727f35b4447_3)))
             ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
             (forall ((@x2 Term))
              (! (implies
                (HasType
                 @x2
                 (FStar.Tactics.CanonMonoid.exp uu___864 x_f5043e53ed26c6f578a4573d7d9f6bc3_1))
                ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType
                     @x3
                     (FStar.Tactics.CanonMonoid.exp uu___864 x_f5043e53ed26c6f578a4573d7d9f6bc3_1))
                    ;; def=FStar.Tactics.CanonMonoid.fst(73,48-77,14); use=FStar.Tactics.CanonMonoid.fst(75,8-77,14)
                    (=
                     x_92c487fbb65d9cecc3eee727f35b4447_3
                     (FStar.Tactics.CanonMonoid.Mult
                      uu___864
                      x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                      @x2
                      @x3)))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonMonoid.fst(77,18-77,37)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.unit)
                       ;; def=FStar.Tactics.CanonMonoid.fst(67,8-68,67); use=FStar.Tactics.CanonMonoid.fst(77,18-77,37)
                       (=
                        (FStar.Tactics.CanonMonoid.mldenote
                         uu___864
                         x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                         x_456dd88b2de268cf4674252a4c4c74dc_2
                         (FStar.List.Tot.Base.op_At
                          uu___864
                          x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                          (FStar.Tactics.CanonMonoid.flatten
                           uu___864
                           x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                           @x2)
                          (FStar.Tactics.CanonMonoid.flatten
                           uu___864
                           x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                           @x3)))
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok uu___864)
                            x_f5043e53ed26c6f578a4573d7d9f6bc3_1)
                           x_456dd88b2de268cf4674252a4c4c74dc_2)
                          (FStar.Tactics.CanonMonoid.mldenote
                           uu___864
                           x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                           x_456dd88b2de268cf4674252a4c4c74dc_2
                           (FStar.Tactics.CanonMonoid.flatten
                            uu___864
                            x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                            @x2)))
                         (FStar.Tactics.CanonMonoid.mldenote
                          uu___864
                          x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                          x_456dd88b2de268cf4674252a4c4c74dc_2
                          (FStar.Tactics.CanonMonoid.flatten
                           uu___864
                           x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                           @x3)))))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
                      (and
                       ;; def=FStar.Tactics.CanonMonoid.fst(73,35-78,60); use=FStar.Tactics.CanonMonoid.fst(78,36-78,38)
                       (or
                        label_4
                        ;; def=FStar.Tactics.CanonMonoid.fst(75,2-78,60); use=FStar.Tactics.CanonMonoid.fst(78,36-78,38)
                        (Valid
                         ;; def=FStar.Tactics.CanonMonoid.fst(75,2-78,60); use=FStar.Tactics.CanonMonoid.fst(78,36-78,38)
                         (Prims.precedes
                          uu___864
                          uu___864
                          (FStar.Algebra.Monoid.monoid uu___864 x_f5043e53ed26c6f578a4573d7d9f6bc3_1)
                          (FStar.Algebra.Monoid.monoid uu___864 x_f5043e53ed26c6f578a4573d7d9f6bc3_1)
                          x_456dd88b2de268cf4674252a4c4c74dc_2
                          x_456dd88b2de268cf4674252a4c4c74dc_2))
                        ;; def=FStar.Tactics.CanonMonoid.fst(75,2-78,60); use=FStar.Tactics.CanonMonoid.fst(78,36-78,38)
                        (Valid
                         ;; def=FStar.Tactics.CanonMonoid.fst(75,2-78,60); use=FStar.Tactics.CanonMonoid.fst(78,36-78,38)
                         (Prims.precedes
                          uu___864
                          uu___864
                          (FStar.Tactics.CanonMonoid.exp
                           uu___864
                           x_f5043e53ed26c6f578a4573d7d9f6bc3_1)
                          (FStar.Tactics.CanonMonoid.exp
                           uu___864
                           x_f5043e53ed26c6f578a4573d7d9f6bc3_1)
                          @x2
                          x_92c487fbb65d9cecc3eee727f35b4447_3)))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType
                            @x5
                            (FStar.Tactics.CanonMonoid.exp
                             uu___864
                             x_f5043e53ed26c6f578a4573d7d9f6bc3_1))
                           ;; def=FStar.Tactics.CanonMonoid.fst(73,48-77,11); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
                           (= @x2 @x5))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonMonoid.fst(78,18-78,33)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.unit)
                              ;; def=FStar.Tactics.CanonMonoid.fst(74,10-74,49); use=FStar.Tactics.CanonMonoid.fst(78,18-78,33)
                              (=
                               (FStar.Tactics.CanonMonoid.mdenote
                                uu___864
                                x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                                x_456dd88b2de268cf4674252a4c4c74dc_2
                                @x2)
                               (FStar.Tactics.CanonMonoid.mldenote
                                uu___864
                                x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                                x_456dd88b2de268cf4674252a4c4c74dc_2
                                (FStar.Tactics.CanonMonoid.flatten
                                 uu___864
                                 x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                                 @x2))))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
                             (and
                              ;; def=FStar.Tactics.CanonMonoid.fst(73,35-78,60); use=FStar.Tactics.CanonMonoid.fst(78,58-78,60)
                              (or
                               label_5
                               ;; def=FStar.Tactics.CanonMonoid.fst(75,2-78,60); use=FStar.Tactics.CanonMonoid.fst(78,58-78,60)
                               (Valid
                                ;; def=FStar.Tactics.CanonMonoid.fst(75,2-78,60); use=FStar.Tactics.CanonMonoid.fst(78,58-78,60)
                                (Prims.precedes
                                 uu___864
                                 uu___864
                                 (FStar.Algebra.Monoid.monoid
                                  uu___864
                                  x_f5043e53ed26c6f578a4573d7d9f6bc3_1)
                                 (FStar.Algebra.Monoid.monoid
                                  uu___864
                                  x_f5043e53ed26c6f578a4573d7d9f6bc3_1)
                                 x_456dd88b2de268cf4674252a4c4c74dc_2
                                 x_456dd88b2de268cf4674252a4c4c74dc_2))
                               ;; def=FStar.Tactics.CanonMonoid.fst(75,2-78,60); use=FStar.Tactics.CanonMonoid.fst(78,58-78,60)
                               (Valid
                                ;; def=FStar.Tactics.CanonMonoid.fst(75,2-78,60); use=FStar.Tactics.CanonMonoid.fst(78,58-78,60)
                                (Prims.precedes
                                 uu___864
                                 uu___864
                                 (FStar.Tactics.CanonMonoid.exp
                                  uu___864
                                  x_f5043e53ed26c6f578a4573d7d9f6bc3_1)
                                 (FStar.Tactics.CanonMonoid.exp
                                  uu___864
                                  x_f5043e53ed26c6f578a4573d7d9f6bc3_1)
                                 @x3
                                 x_92c487fbb65d9cecc3eee727f35b4447_3)))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x7
                                   (FStar.Tactics.CanonMonoid.exp
                                    uu___864
                                    x_f5043e53ed26c6f578a4573d7d9f6bc3_1))
                                  ;; def=FStar.Tactics.CanonMonoid.fst(73,48-77,14); use=FStar.Tactics.CanonMonoid.fst(75,2-78,60)
                                  (= @x3 @x7))
                                 ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonMonoid.fst(78,40-78,55)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.unit)
                                     ;; def=FStar.Tactics.CanonMonoid.fst(74,10-74,49); use=FStar.Tactics.CanonMonoid.fst(78,40-78,55)
                                     (=
                                      (FStar.Tactics.CanonMonoid.mdenote
                                       uu___864
                                       x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                                       x_456dd88b2de268cf4674252a4c4c74dc_2
                                       @x3)
                                      (FStar.Tactics.CanonMonoid.mldenote
                                       uu___864
                                       x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                                       x_456dd88b2de268cf4674252a4c4c74dc_2
                                       (FStar.Tactics.CanonMonoid.flatten
                                        uu___864
                                        x_f5043e53ed26c6f578a4573d7d9f6bc3_1
                                        @x3))))
                                    ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonMonoid.fst(78,40-78,55)
                                    (Valid
                                     ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.CanonMonoid.fst(78,40-78,55)
                                     (ApplyTT @x1 @x8)))
                                   :qid @query.13)))
                                :qid @query.12))))
                            :qid @query.11)))
                         :qid @query.10))))
                     :qid @query.9)))
                  :qid @query.8)))
               :qid @query.7)))))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.CanonMonoid.flatten_correct, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___319 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_349896d2afdba15af8acee08b6ff1a58 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(81,16-81,68); use=FStar.Tactics.CanonMonoid.fst(81,16-81,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_349896d2afdba15af8acee08b6ff1a58 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_349896d2afdba15af8acee08b6ff1a58 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_349896d2afdba15af8acee08b6ff1a58))
  :named refinement_kinding_Tm_refine_349896d2afdba15af8acee08b6ff1a58))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(81,16-81,68); use=FStar.Tactics.CanonMonoid.fst(81,16-81,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_349896d2afdba15af8acee08b6ff1a58 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.CanonMonoid.fst(81,16-81,68); use=FStar.Tactics.CanonMonoid.fst(81,16-81,68)
      (=
       (FStar.Tactics.CanonMonoid.mldenote
        @u2
        @x3
        @x4
        (FStar.Tactics.CanonMonoid.flatten @u2 @x3 @x5))
       (FStar.Tactics.CanonMonoid.mldenote
        @u2
        @x3
        @x4
        (FStar.Tactics.CanonMonoid.flatten @u2 @x3 @x6)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_349896d2afdba15af8acee08b6ff1a58 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_349896d2afdba15af8acee08b6ff1a58))
  :named refinement_interpretation_Tm_refine_349896d2afdba15af8acee08b6ff1a58))
; haseq for Tm_refine_349896d2afdba15af8acee08b6ff1a58
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.CanonMonoid.fst(81,16-81,68); use=FStar.Tactics.CanonMonoid.fst(81,16-81,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_349896d2afdba15af8acee08b6ff1a58 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_349896d2afdba15af8acee08b6ff1a58 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_349896d2afdba15af8acee08b6ff1a58))
  :named haseqTm_refine_349896d2afdba15af8acee08b6ff1a58))
; Encoding query formula : forall (a: Type)
;   (m: FStar.Algebra.Monoid.monoid a)
;   (e1: FStar.Tactics.CanonMonoid.exp a)
;   (e2: FStar.Tactics.CanonMonoid.exp a)
;   (_:
;   Prims.squash (FStar.Tactics.CanonMonoid.mldenote m (FStar.Tactics.CanonMonoid.flatten e1) ==
;       FStar.Tactics.CanonMonoid.mldenote m (FStar.Tactics.CanonMonoid.flatten e2))).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     FStar.Tactics.CanonMonoid.mdenote m e1 ==
;     FStar.Tactics.CanonMonoid.mldenote m (FStar.Tactics.CanonMonoid.flatten e1) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.Tactics.CanonMonoid.mdenote m e2 ==
;         FStar.Tactics.CanonMonoid.mldenote m (FStar.Tactics.CanonMonoid.flatten e2) ==>
;         FStar.Tactics.CanonMonoid.mdenote m e1 == FStar.Tactics.CanonMonoid.mdenote m e2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let monoid_reflect’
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
       (HasType @x0 (Tm_type uu___319))
       (HasType @x1 (FStar.Algebra.Monoid.monoid uu___319 @x0))
       (HasType @x2 (FStar.Tactics.CanonMonoid.exp uu___319 @x0))
       (HasType @x3 (FStar.Tactics.CanonMonoid.exp uu___319 @x0))
       (HasType @x4 (Tm_refine_349896d2afdba15af8acee08b6ff1a58 uu___319 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonMonoid.fst(83,2-83,17)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 Prims.unit)
          ;; def=FStar.Tactics.CanonMonoid.fst(74,10-74,49); use=FStar.Tactics.CanonMonoid.fst(83,2-83,17)
          (=
           (FStar.Tactics.CanonMonoid.mdenote uu___319 @x0 @x1 @x2)
           (FStar.Tactics.CanonMonoid.mldenote
            uu___319
            @x0
            @x1
            (FStar.Tactics.CanonMonoid.flatten uu___319 @x0 @x2))))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.CanonMonoid.fst(83,24-83,39)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.Tactics.CanonMonoid.fst(74,10-74,49); use=FStar.Tactics.CanonMonoid.fst(83,24-83,39)
             (=
              (FStar.Tactics.CanonMonoid.mdenote uu___319 @x0 @x1 @x3)
              (FStar.Tactics.CanonMonoid.mldenote
               uu___319
               @x0
               @x1
               (FStar.Tactics.CanonMonoid.flatten uu___319 @x0 @x3))))
            ;; def=FStar.Tactics.CanonMonoid.fst(82,13-82,43); use=FStar.Tactics.CanonMonoid.fst(83,24-83,44)
            (or
             label_1
             ;; def=FStar.Tactics.CanonMonoid.fst(82,13-82,43); use=FStar.Tactics.CanonMonoid.fst(83,24-83,44)
             (=
              (FStar.Tactics.CanonMonoid.mdenote uu___319 @x0 @x1 @x2)
              (FStar.Tactics.CanonMonoid.mdenote uu___319 @x0 @x1 @x3))))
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

; QUERY ID: (FStar.Tactics.CanonMonoid.monoid_reflect, 1)
; STATUS: unsat
