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

(declare-fun FStar.Calc.calc_pack (Universe Term Term Term Term) Term)
(declare-fun FStar.Pervasives.spinoff (Term) Term)
(declare-fun FStar.Preorder.relation (Universe Term) Term)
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
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_imp (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_pre () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
; _: unit -> prop
(declare-fun Tm_arrow_1584e4c87a457f1777a95c06e090cc58 () Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; [@@@ strictly_positive]p: prop -> [@@@ strictly_positive]q: prop -> prop
(declare-fun Tm_arrow_ff675e7e03481b1254271b87c64a15e2 () Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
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
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: Name FStar.Pure.BreakVC.break_wp; Namespace FStar.Pure.BreakVC
(assert
 (! ;; def=FStar.Pure.BreakVC.fsti(5,25-5,29); use=FStar.Pure.BreakVC.fsti(17,29-19,11)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
     (and
      ;; def=FStar.Pure.BreakVC.fsti(5,25-5,29); use=FStar.Pure.BreakVC.fsti(17,29-19,11)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Pure.BreakVC_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
    :qid FStar.Pure.BreakVC_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
  :named FStar.Pure.BreakVC_interpretation_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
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
; interpretation_Tm_arrow_ff675e7e03481b1254271b87c64a15e2
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! ;; def=Prims.fst(172,44-172,89); use=Prims.fst(172,44-172,89)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ff675e7e03481b1254271b87c64a15e2)
     (and
      ;; def=Prims.fst(172,44-172,89); use=Prims.fst(172,44-172,89)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.prop) (HasType @x2 Prims.prop))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Prims_interpretation_Tm_arrow_ff675e7e03481b1254271b87c64a15e2.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(172,44-172,89); use=Prims.fst(172,44-172,89)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.prop) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Prims_interpretation_Tm_arrow_ff675e7e03481b1254271b87c64a15e2.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_ff675e7e03481b1254271b87c64a15e2))
    :qid Prims_interpretation_Tm_arrow_ff675e7e03481b1254271b87c64a15e2))
  :named Prims_interpretation_Tm_arrow_ff675e7e03481b1254271b87c64a15e2))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Preorder.relation
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.relation @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid equation_FStar.Preorder.relation))
  :named equation_FStar.Preorder.relation))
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
; Equation for Prims.pure_pre
;;; Fact-ids: Name Prims.pure_pre; Namespace Prims
(assert
 (! (= Prims.pure_pre Prims.prop) :named equation_Prims.pure_pre))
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
; function token typing
;;; Fact-ids: Name Prims.pure_pre; Namespace Prims
(assert
 (! (HasType Prims.pure_pre (Tm_type U_zero)) :named function_token_typing_Prims.pure_pre))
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
; kinding_Tm_arrow_1584e4c87a457f1777a95c06e090cc58
;;; Fact-ids: Name FStar.Pure.BreakVC.break_wp; Namespace FStar.Pure.BreakVC
(assert
 (! (HasType Tm_arrow_1584e4c87a457f1777a95c06e090cc58 (Tm_type U_zero))
  :named kinding_Tm_arrow_1584e4c87a457f1777a95c06e090cc58))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_arrow_ff675e7e03481b1254271b87c64a15e2
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (HasType Tm_arrow_ff675e7e03481b1254271b87c64a15e2 (Tm_type U_zero))
  :named kinding_Tm_arrow_ff675e7e03481b1254271b87c64a15e2))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Lemma: FStar.Pervasives.spinoff_equiv
;;; Fact-ids: Name FStar.Pervasives.spinoff_equiv; Namespace FStar.Pervasives
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.prop)
     ;; def=FStar.Pervasives.fsti(123,35-123,53); use=FStar.Pervasives.fsti(123,35-123,53)
     (iff
      ;; def=FStar.Pervasives.fsti(123,19-123,20); use=FStar.Pervasives.fsti(123,36-123,37)
      (Valid
       ;; def=FStar.Pervasives.fsti(123,19-123,20); use=FStar.Pervasives.fsti(123,36-123,37)
       @x0)
      ;; def=FStar.Pervasives.fsti(123,43-123,52); use=FStar.Pervasives.fsti(123,43-123,52)
      (Valid
       ;; def=FStar.Pervasives.fsti(123,43-123,52); use=FStar.Pervasives.fsti(123,43-123,52)
       (FStar.Pervasives.spinoff @x0))))
    :pattern ((FStar.Pervasives.spinoff @x0))
    :qid lemma_FStar.Pervasives.spinoff_equiv))
  :named lemma_FStar.Pervasives.spinoff_equiv))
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
;;; Fact-ids: Name FStar.Calc.calc_pack; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fsti(46,4-46,13); use=FStar.Calc.fsti(46,4-46,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.Calc.calc_pack @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Calc.calc_pack @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Calc.calc_pack))
  :named typing_FStar.Calc.calc_pack))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.spinoff; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(119,4-119,11); use=FStar.Pervasives.fsti(119,4-119,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (FStar.Pervasives.spinoff @x0) Prims.prop))
    :pattern ((FStar.Pervasives.spinoff @x0))
    :qid typing_FStar.Pervasives.spinoff))
  :named typing_FStar.Pervasives.spinoff))
; free var typing
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.relation @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid typing_FStar.Preorder.relation))
  :named typing_FStar.Preorder.relation))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
;;; Fact-ids: Name Prims.pure_pre; Namespace Prims
(assert
 (! (HasType Prims.pure_pre (Tm_type U_zero)) :named typing_Prims.pure_pre))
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
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_4ed63a35fa50d8ffded1d88b0286631a () Term)
; typing_Tm_abs_4ed63a35fa50d8ffded1d88b0286631a
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_4ed63a35fa50d8ffded1d88b0286631a Tm_arrow_ff675e7e03481b1254271b87c64a15e2)
  :named typing_Tm_abs_4ed63a35fa50d8ffded1d88b0286631a))
; interpretation_Tm_abs_4ed63a35fa50d8ffded1d88b0286631a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pure.BreakVC.fst(19,4-19,7); use=FStar.Pure.BreakVC.fst(15,2-23,3)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Tm_abs_4ed63a35fa50d8ffded1d88b0286631a @x0) @x1) (Prims.l_imp @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_4ed63a35fa50d8ffded1d88b0286631a @x0) @x1))
    :qid interpretation_Tm_abs_4ed63a35fa50d8ffded1d88b0286631a))
  :named interpretation_Tm_abs_4ed63a35fa50d8ffded1d88b0286631a))
; x4: pure_pre -> y5: pure_pre -> prop
(declare-fun Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd () Term)
; kinding_Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd (Tm_type U_zero))
  :named kinding_Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(291,40-291,48); use=FStar.Pure.BreakVC.fst(15,2-23,3)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd))
    :qid FStar.Pure.BreakVC_pre_typing_Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd))
  :named FStar.Pure.BreakVC_pre_typing_Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd))
; interpretation_Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(291,40-291,48); use=FStar.Pure.BreakVC.fst(15,2-23,3)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd)
     (and
      ;; def=Prims.fst(291,40-291,48); use=FStar.Pure.BreakVC.fst(15,2-23,3)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.pure_pre) (HasType @x2 Prims.pure_pre))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Pure.BreakVC_interpretation_Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(291,40-291,48); use=FStar.Pure.BreakVC.fst(15,2-23,3)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.pure_pre) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Pure.BreakVC_interpretation_Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd))
    :qid FStar.Pure.BreakVC_interpretation_Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd))
  :named FStar.Pure.BreakVC_interpretation_Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd))
(declare-fun Tm_abs_ee477f92c092ac53add9e30d9da30eb1 () Term)
; typing_Tm_abs_ee477f92c092ac53add9e30d9da30eb1
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_ee477f92c092ac53add9e30d9da30eb1 Tm_arrow_353f2fad28c2c6d6929ca6e6ea101bbd)
  :named typing_Tm_abs_ee477f92c092ac53add9e30d9da30eb1))
; interpretation_Tm_abs_ee477f92c092ac53add9e30d9da30eb1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pure.BreakVC.fst(17,4-17,6); use=FStar.Pure.BreakVC.fst(15,2-23,3)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_ee477f92c092ac53add9e30d9da30eb1 @x0) @x1)
     (Prims.eq2 U_zero Prims.pure_pre @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_ee477f92c092ac53add9e30d9da30eb1 @x0) @x1))
    :qid interpretation_Tm_abs_ee477f92c092ac53add9e30d9da30eb1))
  :named interpretation_Tm_abs_ee477f92c092ac53add9e30d9da30eb1))
; _: unit   -> squash (Calc.calc_pack [(fun x6 y7 -> x6 ==> y7 <: prop); fun x4 y5 -> x4 == y5 <: prop]           (spinoff (p ()))           (p ()))
(declare-fun Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6 (Term) Term)
; kinding_Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Pure.BreakVC.fst(15,2-23,3)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6))
  :named kinding_Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Pure.BreakVC.fst(15,2-23,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6 @x2)))
    :qid FStar.Pure.BreakVC_pre_typing_Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6))
  :named FStar.Pure.BreakVC_pre_typing_Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6))
; interpretation_Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Pure.BreakVC.fst(15,2-23,3)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6 @x1))
     (and
      ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Pure.BreakVC.fst(15,2-23,3)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.unit)
         (HasType
          (ApplyTT @x0 @x2)
          (Prims.squash
           (FStar.Calc.calc_pack
            U_zero
            Prims.prop
            (Prims.Cons
             U_zero
             (FStar.Preorder.relation U_zero Prims.prop)
             Tm_abs_4ed63a35fa50d8ffded1d88b0286631a
             (Prims.Cons
              U_zero
              (FStar.Preorder.relation U_zero Prims.pure_pre)
              Tm_abs_ee477f92c092ac53add9e30d9da30eb1
              (Prims.Nil U_zero (FStar.Preorder.relation U_zero Prims.pure_pre))))
            (FStar.Pervasives.spinoff (ApplyTT @x1 Tm_unit))
            (ApplyTT @x1 Tm_unit)))))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Pure.BreakVC_interpretation_Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6 @x1)))
    :qid FStar.Pure.BreakVC_interpretation_Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6))
  :named FStar.Pure.BreakVC_interpretation_Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6))







(declare-fun Tm_abs_f31299340548917a9b935d6fd82d1a69 (Term) Term)
; typing_Tm_abs_f31299340548917a9b935d6fd82d1a69
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(322,2-322,58); use=FStar.Pure.BreakVC.fst(15,2-23,3)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_f31299340548917a9b935d6fd82d1a69 @x0)
     Tm_arrow_1584e4c87a457f1777a95c06e090cc58)
    :pattern ((Tm_abs_f31299340548917a9b935d6fd82d1a69 @x0))
    :qid typing_Tm_abs_f31299340548917a9b935d6fd82d1a69))
  :named typing_Tm_abs_f31299340548917a9b935d6fd82d1a69))
; interpretation_Tm_abs_f31299340548917a9b935d6fd82d1a69
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(322,2-322,58); use=FStar.Pure.BreakVC.fst(15,2-23,3)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_f31299340548917a9b935d6fd82d1a69 @x1) @x0)
     (Prims.l_imp (Prims.eq2 U_zero Prims.unit @x0 Tm_unit) (ApplyTT @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_f31299340548917a9b935d6fd82d1a69 @x1) @x0))
    :qid interpretation_Tm_abs_f31299340548917a9b935d6fd82d1a69))
  :named interpretation_Tm_abs_f31299340548917a9b935d6fd82d1a69))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(322,2-322,58); use=FStar.Pure.BreakVC.fst(15,2-23,3)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero Prims.unit (Tm_abs_f31299340548917a9b935d6fd82d1a69 @x0)))
     ;; def=Prims.fst(322,2-322,58); use=FStar.Pure.BreakVC.fst(15,2-23,3)
     (forall ((@x1 Term))
      (! (implies
        (and
         (HasType @x1 Prims.unit)
         ;; def=Prims.fst(322,26-322,41); use=FStar.Pure.BreakVC.fst(15,2-23,3)
         (= @x1 Tm_unit))
        ;; def=Prims.fst(322,46-322,58); use=FStar.Pure.BreakVC.fst(15,2-23,3)
        (Valid
         ;; def=Prims.fst(322,46-322,58); use=FStar.Pure.BreakVC.fst(15,2-23,3)
         (ApplyTT @x0 @x1)))
       :qid l_quant_interp_b8e2cd65d5852bce71a30e95ba98435d.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero Prims.unit (Tm_abs_f31299340548917a9b935d6fd82d1a69 @x0))))
    :qid l_quant_interp_b8e2cd65d5852bce71a30e95ba98435d))
  :named l_quant_interp_b8e2cd65d5852bce71a30e95ba98435d))
; _: unit   -> squash (Calc.calc_pack [             (fun x8 y9 -> x8 ==> y9 <: prop);             (fun x6 y7 -> x6 ==> y7 <: prop);             fun x4 y5 -> x4 == y5 <: prop           ]           (spinoff (p ()))           (forall (return_val: unit). return_val == () ==> p return_val))
(declare-fun Tm_arrow_329a6245d2a8ef7259546990ea4b94b1 (Term) Term)
; kinding_Tm_arrow_329a6245d2a8ef7259546990ea4b94b1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Pure.BreakVC.fst(15,2-23,3)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_329a6245d2a8ef7259546990ea4b94b1 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_329a6245d2a8ef7259546990ea4b94b1 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_329a6245d2a8ef7259546990ea4b94b1))
  :named kinding_Tm_arrow_329a6245d2a8ef7259546990ea4b94b1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Pure.BreakVC.fst(15,2-23,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_329a6245d2a8ef7259546990ea4b94b1 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_329a6245d2a8ef7259546990ea4b94b1 @x2)))
    :qid FStar.Pure.BreakVC_pre_typing_Tm_arrow_329a6245d2a8ef7259546990ea4b94b1))
  :named FStar.Pure.BreakVC_pre_typing_Tm_arrow_329a6245d2a8ef7259546990ea4b94b1))
; interpretation_Tm_arrow_329a6245d2a8ef7259546990ea4b94b1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Pure.BreakVC.fst(15,2-23,3)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_329a6245d2a8ef7259546990ea4b94b1 @x1))
     (and
      ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.Pure.BreakVC.fst(15,2-23,3)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.unit)
         (HasType
          (ApplyTT @x0 @x2)
          (Prims.squash
           (FStar.Calc.calc_pack
            U_zero
            Prims.prop
            (Prims.Cons
             U_zero
             (FStar.Preorder.relation U_zero Prims.prop)
             Tm_abs_4ed63a35fa50d8ffded1d88b0286631a
             (Prims.Cons
              U_zero
              (FStar.Preorder.relation U_zero Prims.prop)
              Tm_abs_4ed63a35fa50d8ffded1d88b0286631a
              (Prims.Cons
               U_zero
               (FStar.Preorder.relation U_zero Prims.pure_pre)
               Tm_abs_ee477f92c092ac53add9e30d9da30eb1
               (Prims.Nil U_zero (FStar.Preorder.relation U_zero Prims.pure_pre)))))
            (FStar.Pervasives.spinoff (ApplyTT @x1 Tm_unit))
            (Prims.l_Forall U_zero Prims.unit (Tm_abs_f31299340548917a9b935d6fd82d1a69 @x1))))))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Pure.BreakVC_interpretation_Tm_arrow_329a6245d2a8ef7259546990ea4b94b1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_329a6245d2a8ef7259546990ea4b94b1 @x1)))
    :qid FStar.Pure.BreakVC_interpretation_Tm_arrow_329a6245d2a8ef7259546990ea4b94b1))
  :named FStar.Pure.BreakVC_interpretation_Tm_arrow_329a6245d2a8ef7259546990ea4b94b1))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (FStar.Pervasives.spinoff (p ()) ==>
;           (forall (return_val: Prims.unit). return_val == () ==> p return_val)) ==>
;         p pure_result) ==>
;     (forall (_: Prims.unit).
;         (* - Could not prove post-condition *)
;         forall (b: Prims.unit) (any_result: Prims.prop).
;           p () == any_result ==>
;           (forall (_: Prims.unit).
;               (* - Could not prove post-condition *)
;               forall (b: Prims.unit) (any_result: Prims.prop).
;                 p () == any_result ==>
;                 (forall (_: Prims.unit).
;                     (* - Could not prove post-condition *)
;                     forall (b: Prims.unit) (any_result: Prims.prop).
;                       p () == any_result ==>
;                       (forall (_: Prims.squash (FStar.Pervasives.spinoff (p ()))).
;                           (* - Could not prove post-condition *)
;                           forall (b: Prims.unit) (any_result: Prims.prop).
;                             p () == any_result ==>
;                             (forall (pure_result: Prims.unit).
;                                 (p () <==> FStar.Pervasives.spinoff (p ())) ==> p ())))) /\
;           (forall (any_result:
;               (_: Prims.unit
;                   -> Prims.squash (FStar.Calc.calc_pack [
;                             (fun x6 y7 -> x6 ==> y7 <: Prims.prop);
;                             fun x4 y5 -> x4 == y5 <: Prims.prop
;                           ]
;                           (FStar.Pervasives.spinoff (p ()))
;                           (p ()))))
;               (_: Prims.unit).
;               (* - Could not prove post-condition *)
;               forall (b: Prims.unit) (any_result: Prims.prop).
;                 p () == any_result ==>
;                 (forall (_: Prims.squash (p ())).
;                     (* - Could not prove post-condition *)
;                     forall (return_val: Prims.unit). return_val == () ==> p return_val))) /\
;     (forall (any_result:
;         (_: Prims.unit
;             -> Prims.squash (FStar.Calc.calc_pack [
;                       (fun x8 y9 -> x8 ==> y9 <: Prims.prop);
;                       (fun x6 y7 -> x6 ==> y7 <: Prims.prop);
;                       fun x4 y5 -> x4 == y5 <: Prims.prop
;                     ]
;                     (FStar.Pervasives.spinoff (p ()))
;                     (forall (return_val: Prims.unit). return_val == () ==> p return_val)))).
;         FStar.Range.labeled FStar.Calc.fsti(80,37-80,50)
;           "Could not prove that this calc-chain is compatible"
;           (forall (x: Prims.prop) (y: Prims.prop).
;               (exists (w: Prims.prop).
;                   (exists (w: Prims.prop). (exists (w: Prims.prop). x == w /\ w == w) /\ (w ==> w)) /\
;                   (w ==> y)) ==>
;               x ==> y) /\
;         (forall (pure_result: Prims.unit).
;             (FStar.Pervasives.spinoff (p ()) ==>
;               (forall (return_val: Prims.unit). return_val == () ==> p return_val)) ==>
;             p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let aux2’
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
      (HasType @x0 (Prims.pure_post U_zero Prims.unit))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Pure.BreakVC.fst(15,2-23,3)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              (implies
               ;; def=FStar.Pure.BreakVC.fsti(6,11-6,25); use=FStar.Pure.BreakVC.fst(15,2-23,3)
               (Valid
                ;; def=FStar.Pure.BreakVC.fsti(6,11-6,25); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                (FStar.Pervasives.spinoff (ApplyTT @x0 Tm_unit)))
               ;; def=Prims.fst(322,2-322,58); use=FStar.Pervasives.fsti(192,2-192,14)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 Prims.unit)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.Pervasives.fsti(192,2-192,14)
                   (= @x3 Tm_unit))
                  ;; def=Prims.fst(322,46-322,58); use=FStar.Pervasives.fsti(192,2-192,14)
                  (or
                   label_2
                   ;; def=Prims.fst(322,46-322,58); use=FStar.Pervasives.fsti(192,2-192,14)
                   (Valid
                    ;; def=Prims.fst(322,46-322,58); use=FStar.Pervasives.fsti(192,2-192,14)
                    (ApplyTT @x0 @x3))))
                 :qid @query.3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Pure.BreakVC.fst(15,2-23,3)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Pure.BreakVC.fst(15,2-23,3)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Pure.BreakVC.fst(15,2-23,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Pure.BreakVC.fst(15,2-23,3)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Pure.BreakVC.fst(15,2-23,3)
         (and
          ;; def=FStar.Pure.BreakVC.fst(15,2-23,3); use=FStar.Pure.BreakVC.fst(15,2-23,3)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.unit)
             ;; def=Prims.fst(381,28-381,49); use=FStar.Pure.BreakVC.fst(15,2-23,3)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Prims.unit)
                ;; def=Prims.fst(419,66-419,102); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.prop)
                    ;; def=FStar.Calc.fsti(59,7-59,8); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                    (= (ApplyTT @x0 Tm_unit) @x4))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                   (and
                    ;; def=FStar.Pure.BreakVC.fst(15,2-23,3); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                    (forall ((@x5 Term))
                     (! (implies
                       (HasType @x5 Prims.unit)
                       ;; def=Prims.fst(381,28-381,49); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                       (forall ((@x6 Term))
                        (! (implies
                          (HasType @x6 Prims.unit)
                          ;; def=Prims.fst(419,66-419,102); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                          (forall ((@x7 Term))
                           (! (implies
                             (and
                              (HasType @x7 Prims.prop)
                              ;; def=FStar.Calc.fsti(61,3-61,4); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                              (= (ApplyTT @x0 Tm_unit) @x7))
                             ;; def=FStar.Pure.BreakVC.fst(15,2-23,3); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                             (forall ((@x8 Term))
                              (! (implies
                                (HasType @x8 Prims.unit)
                                ;; def=Prims.fst(381,28-381,49); use=FStar.Pure.BreakVC.fst(19,10-19,30)
                                (forall ((@x9 Term))
                                 (! (implies
                                   (HasType @x9 Prims.unit)
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Pure.BreakVC.fst(19,10-19,30)
                                   (forall ((@x10 Term))
                                    (! (implies
                                      (and
                                       (HasType @x10 Prims.prop)
                                       ;; def=FStar.Calc.fsti(85,24-85,25); use=FStar.Pure.BreakVC.fst(19,10-19,30)
                                       (= (ApplyTT @x0 Tm_unit) @x10))
                                      ;; def=FStar.Pure.BreakVC.fst(19,10-19,30); use=FStar.Pure.BreakVC.fst(19,10-19,30)
                                      (forall ((@x11 Term))
                                       (! (implies
                                         (HasType
                                          @x11
                                          (Prims.squash
                                           (FStar.Pervasives.spinoff (ApplyTT @x0 Tm_unit))))
                                         ;; def=Prims.fst(381,28-381,49); use=FStar.Pure.BreakVC.fst(19,10-19,30)
                                         (forall ((@x12 Term))
                                          (! (implies
                                            (HasType @x12 Prims.unit)
                                            ;; def=Prims.fst(419,66-419,102); use=FStar.Pure.BreakVC.fst(19,10-19,30)
                                            (forall ((@x13 Term))
                                             (! (implies
                                               (and
                                                (HasType @x13 Prims.prop)
                                                ;; def=FStar.Pervasives.fsti(123,19-123,20); use=FStar.Pure.BreakVC.fst(19,10-19,30)
                                                (= (ApplyTT @x0 Tm_unit) @x13))
                                               ;; def=Prims.fst(409,36-409,97); use=FStar.Pure.BreakVC.fst(19,10-19,23)
                                               (forall ((@x14 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x14 Prims.unit)
                                                   ;; def=FStar.Pervasives.fsti(123,35-123,53); use=FStar.Pure.BreakVC.fst(19,10-19,23)
                                                   (iff
                                                    ;; def=FStar.Pure.BreakVC.fst(19,24-19,30); use=FStar.Pure.BreakVC.fst(19,10-19,23)
                                                    (Valid
                                                     ;; def=FStar.Pure.BreakVC.fst(19,24-19,30); use=FStar.Pure.BreakVC.fst(19,10-19,23)
                                                     (ApplyTT @x0 Tm_unit))
                                                    ;; def=FStar.Pervasives.fsti(123,43-123,52); use=FStar.Pure.BreakVC.fst(19,10-19,23)
                                                    (Valid
                                                     ;; def=FStar.Pervasives.fsti(123,43-123,52); use=FStar.Pure.BreakVC.fst(19,10-19,23)
                                                     (FStar.Pervasives.spinoff (ApplyTT @x0 Tm_unit)))))
                                                  ;; def=FStar.Pure.BreakVC.fst(20,4-20,8); use=FStar.Pure.BreakVC.fst(19,10-19,30)
                                                  (or
                                                   label_3
                                                   ;; def=FStar.Pure.BreakVC.fst(20,4-20,8); use=FStar.Pure.BreakVC.fst(19,10-19,30)
                                                   (Valid
                                                    ;; def=FStar.Pure.BreakVC.fst(20,4-20,8); use=FStar.Pure.BreakVC.fst(19,10-19,30)
                                                    (ApplyTT @x0 Tm_unit))))
                                                 :qid @query.16)))
                                              :qid @query.15)))
                                           :qid @query.14)))
                                        :qid @query.13)))
                                     :qid @query.12)))
                                  :qid @query.11)))
                               :qid @query.10)))
                            :qid @query.9)))
                         :qid @query.8)))
                      :qid @query.7))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                    (forall ((@x5 Term))
                     (! (implies
                       (HasType @x5 (Tm_arrow_f7131ea2afc15b6e17c9d1a2c9f3e0e6 @x0))
                       ;; def=FStar.Pure.BreakVC.fst(15,2-23,3); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                       (forall ((@x6 Term))
                        (! (implies
                          (HasType @x6 Prims.unit)
                          ;; def=Prims.fst(381,28-381,49); use=FStar.Pure.BreakVC.fst(21,10-21,12)
                          (forall ((@x7 Term))
                           (! (implies
                             (HasType @x7 Prims.unit)
                             ;; def=Prims.fst(419,66-419,102); use=FStar.Pure.BreakVC.fst(21,10-21,12)
                             (forall ((@x8 Term))
                              (! (implies
                                (and
                                 (HasType @x8 Prims.prop)
                                 ;; def=FStar.Calc.fsti(85,21-85,22); use=FStar.Pure.BreakVC.fst(21,10-21,12)
                                 (= (ApplyTT @x0 Tm_unit) @x8))
                                ;; def=FStar.Pure.BreakVC.fst(21,10-21,12); use=FStar.Pure.BreakVC.fst(21,10-21,12)
                                (forall ((@x9 Term))
                                 (! (implies
                                   (HasType @x9 (Prims.squash (ApplyTT @x0 Tm_unit)))
                                   ;; def=Prims.fst(322,2-322,58); use=FStar.Pure.BreakVC.fst(21,10-21,12)
                                   (forall ((@x10 Term))
                                    (! (implies
                                      (and
                                       (HasType @x10 Prims.unit)
                                       ;; def=Prims.fst(322,26-322,41); use=FStar.Pure.BreakVC.fst(21,10-21,12)
                                       (= @x10 Tm_unit))
                                      ;; def=Prims.fst(322,46-322,58); use=FStar.Pure.BreakVC.fst(21,10-21,12)
                                      (or
                                       label_4
                                       ;; def=Prims.fst(322,46-322,58); use=FStar.Pure.BreakVC.fst(21,10-21,12)
                                       (Valid
                                        ;; def=Prims.fst(322,46-322,58); use=FStar.Pure.BreakVC.fst(21,10-21,12)
                                        (ApplyTT @x0 @x10))))
                                     :qid @query.22)))
                                  :qid @query.21)))
                               :qid @query.20)))
                            :qid @query.19)))
                         :qid @query.18)))
                      :qid @query.17))))
                  :qid @query.6)))
               :qid @query.5)))
            :qid @query.4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Pure.BreakVC.fst(15,2-23,3)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Tm_arrow_329a6245d2a8ef7259546990ea4b94b1 @x0))
             ;; def=Prims.fst(409,29-409,97); use=FStar.Pure.BreakVC.fst(15,2-23,3)
             (and
              ;; def=FStar.Calc.fsti(43,4-43,55); use=FStar.Calc.fsti(43,4-43,55)
              (forall ((@x3 Term) (@x4 Term))
               (! (implies
                 (and
                  (HasType @x3 Prims.prop)
                  (HasType @x4 Prims.prop)
                  ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                  (exists ((@x5 Term))
                   (! (and
                     (HasType @x5 Prims.prop)
                     ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                     (exists ((@x6 Term))
                      (! (and
                        (HasType @x6 Prims.prop)
                        ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                        (exists ((@x7 Term))
                         (! (and
                           (HasType @x7 Prims.prop)
                           ;; def=FStar.Calc.fsti(36,12-36,18); use=FStar.Calc.fsti(36,12-36,18)
                           (= @x3 @x7)
                           ;; def=FStar.Pure.BreakVC.fst(17,4-17,6); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                           (= @x7 @x6))
                          :qid @query.27))
                        ;; def=FStar.Pure.BreakVC.fst(19,4-19,7); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                        (implies
                         ;; def=FStar.Calc.fsti(38,24-38,25); use=FStar.Calc.fsti(38,62-38,63)
                         (Valid
                          ;; def=FStar.Calc.fsti(38,24-38,25); use=FStar.Calc.fsti(38,62-38,63)
                          @x6)
                         ;; def=FStar.Calc.fsti(38,24-38,25); use=FStar.Calc.fsti(38,54-38,55)
                         (Valid
                          ;; def=FStar.Calc.fsti(38,24-38,25); use=FStar.Calc.fsti(38,54-38,55)
                          @x5)))
                       :qid @query.26))
                     ;; def=FStar.Pure.BreakVC.fst(21,4-21,7); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                     (implies
                      ;; def=FStar.Calc.fsti(38,24-38,25); use=FStar.Calc.fsti(38,62-38,63)
                      (Valid
                       ;; def=FStar.Calc.fsti(38,24-38,25); use=FStar.Calc.fsti(38,62-38,63)
                       @x5)
                      ;; def=FStar.Calc.fsti(43,14-43,15); use=FStar.Calc.fsti(43,44-43,45)
                      (Valid
                       ;; def=FStar.Calc.fsti(43,14-43,15); use=FStar.Calc.fsti(43,44-43,45)
                       @x4)))
                    :qid @query.25))
                  ;; def=FStar.Calc.fsti(43,12-43,13); use=FStar.Calc.fsti(43,52-43,53)
                  (Valid
                   ;; def=FStar.Calc.fsti(43,12-43,13); use=FStar.Calc.fsti(43,52-43,53)
                   @x3))
                 ;; def=FStar.Calc.fsti(43,14-43,15); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                 (or
                  label_5
                  ;; def=FStar.Calc.fsti(43,14-43,15); use=FStar.Calc.fsti(43,54-43,55)
                  (Valid
                   ;; def=FStar.Calc.fsti(43,14-43,15); use=FStar.Calc.fsti(43,54-43,55)
                   @x4)))
                :qid @query.24))
              ;; def=Prims.fst(409,36-409,97); use=FStar.Pure.BreakVC.fst(15,2-23,3)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 Prims.unit)
                  ;; def=FStar.Pure.BreakVC.fst(15,7-15,12); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                  (implies
                   ;; def=FStar.Pure.BreakVC.fsti(6,11-6,25); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                   (Valid
                    ;; def=FStar.Pure.BreakVC.fsti(6,11-6,25); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                    (FStar.Pervasives.spinoff (ApplyTT @x0 Tm_unit)))
                   ;; def=Prims.fst(322,2-322,58); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.unit)
                       ;; def=Prims.fst(322,26-322,41); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                       (= @x4 Tm_unit))
                      ;; def=Prims.fst(322,46-322,58); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                      (Valid
                       ;; def=Prims.fst(322,46-322,58); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                       (ApplyTT @x0 @x4)))
                     :qid @query.29))))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.Pure.BreakVC.fst(15,2-23,3)
                  (ApplyTT @x1 @x3)))
                :qid @query.28))))
            :qid @query.23))))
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

; QUERY ID: (FStar.Pure.BreakVC.aux2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Pervasives.spinoff (p ()) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: Prims.pure_post Prims.unit).
;             FStar.Pervasives.spinoff (x ()) ==>
;             (forall (return_val: Prims.unit). return_val == () ==> x return_val)) ==>
;         (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let break_vc’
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
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Pure.BreakVC.fsti(6,11-6,25); use=FStar.Pure.BreakVC.fst(26,2-27,4)
          (Valid
           ;; def=FStar.Pure.BreakVC.fsti(6,11-6,25); use=FStar.Pure.BreakVC.fst(26,2-27,4)
           (FStar.Pervasives.spinoff (ApplyTT @x1 Tm_unit))))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Pure.BreakVC.fst(26,12-26,24)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Pure.BreakVC.fst(26,12-26,24)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                 ;; def=FStar.Pure.BreakVC.fsti(6,11-6,25); use=FStar.Pure.BreakVC.fst(26,12-26,24)
                 (Valid
                  ;; def=FStar.Pure.BreakVC.fsti(6,11-6,25); use=FStar.Pure.BreakVC.fst(26,12-26,24)
                  (FStar.Pervasives.spinoff (ApplyTT @x3 Tm_unit))))
                ;; def=Prims.fst(322,2-322,58); use=FStar.Pure.BreakVC.fst(26,2-27,4)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.unit)
                    ;; def=Prims.fst(322,26-322,41); use=FStar.Pure.BreakVC.fst(26,2-27,4)
                    (= @x4 Tm_unit))
                   ;; def=Prims.fst(322,46-322,58); use=FStar.Pure.BreakVC.fst(26,2-27,4)
                   (Valid
                    ;; def=Prims.fst(322,46-322,58); use=FStar.Pure.BreakVC.fst(26,2-27,4)
                    (ApplyTT @x3 @x4)))
                  :qid @query.4)))
               :qid @query.3)))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Pure.BreakVC.fst(26,2-27,4)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=FStar.Pure.BreakVC.fst(26,2-27,4)
               (or
                label_1
                ;; def=Prims.fst(419,90-419,102); use=FStar.Pure.BreakVC.fst(26,2-27,4)
                (Valid
                 ;; def=Prims.fst(419,90-419,102); use=FStar.Pure.BreakVC.fst(26,2-27,4)
                 (ApplyTT @x1 @x3))))
              :qid @query.5)))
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

; QUERY ID: (FStar.Pure.BreakVC.break_vc, 1)
; STATUS: unsat
