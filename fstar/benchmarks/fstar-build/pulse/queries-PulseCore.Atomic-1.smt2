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
(declare-fun Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a (Term Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813 (Term Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 (Term Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_976a50cc1238854f0130c31a49f3bc6b (Term Term Term) Term)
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
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun PulseCore.IndirectionTheorySep.slprop () Term)
(declare-fun PulseCore.InstantiatedSemantics.emp (Dummy_sort) Term)
(declare-fun PulseCore.InstantiatedSemantics.pure (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.slprop () Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__pred (Universe Term) Term)
; Constructor
(declare-fun PulseCore.Semantics.action (Universe Universe Term Term) Term)
(declare-fun PulseCore.Semantics.post (Universe Universe Term Term) Term)
; Constructor
(declare-fun PulseCore.Semantics.state (Universe) Term)
; _: a -> ens_t s b
(declare-fun
 Tm_arrow_188e938e0b17c6ab4b011bd2241afc94
 (Term Universe Universe Term Term Universe)
 Term)
; _: a -> req_t s
(declare-fun Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 (Term Universe Term Universe) Term)
; p: slprop -> q: slprop -> Prims.prop
(declare-fun Tm_arrow_98859ebce9b8a2c5d2e0037ed1d989a8 () Term)
; _: a -> slprop
(declare-fun Tm_arrow_b99b31520a19c12ff644a19b23356e25 (Term Universe) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
(declare-fun
 Tm_refine_0d9045a140507851cf3260e4f727453c
 (Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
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
; interpretation_Tm_arrow_98859ebce9b8a2c5d2e0037ed1d989a8
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.implies; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(27,19-27,33); use=PulseCore.InstantiatedSemantics.fsti(27,19-27,33)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_98859ebce9b8a2c5d2e0037ed1d989a8)
     (and
      ;; def=PulseCore.InstantiatedSemantics.fsti(27,19-27,33); use=PulseCore.InstantiatedSemantics.fsti(27,19-27,33)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 PulseCore.InstantiatedSemantics.slprop)
          (HasType @x2 PulseCore.InstantiatedSemantics.slprop))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid
         PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_98859ebce9b8a2c5d2e0037ed1d989a8.1))
      (IsTotFun @x0)
      ;; def=PulseCore.InstantiatedSemantics.fsti(27,19-27,33); use=PulseCore.InstantiatedSemantics.fsti(27,19-27,33)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 PulseCore.InstantiatedSemantics.slprop) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_98859ebce9b8a2c5d2e0037ed1d989a8.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_98859ebce9b8a2c5d2e0037ed1d989a8))
    :qid PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_98859ebce9b8a2c5d2e0037ed1d989a8))
  :named PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_98859ebce9b8a2c5d2e0037ed1d989a8))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for PulseCore.InstantiatedSemantics.slprop
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (= PulseCore.InstantiatedSemantics.slprop PulseCore.IndirectionTheorySep.slprop)
  :named equation_PulseCore.InstantiatedSemantics.slprop))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.IndirectionTheorySep.slprop))
; function token typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (HasType
   PulseCore.InstantiatedSemantics.slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.InstantiatedSemantics.slprop))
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
; kinding_Tm_arrow_98859ebce9b8a2c5d2e0037ed1d989a8
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.implies; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (HasType
   Tm_arrow_98859ebce9b8a2c5d2e0037ed1d989a8
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_98859ebce9b8a2c5d2e0037ed1d989a8))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; Typing for non-total arrows
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(136,7-138,40); use=PulseCore.Semantics.fst(138,11-138,40)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=PulseCore.Semantics.fst(136,7-138,40); use=PulseCore.Semantics.fst(138,11-138,40)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (PulseCore.Semantics.state @u1))
        (HasType @x5 (Tm_type @u2))
        (HasType @x6 (PulseCore.Semantics.action @u1 @u0 @x4 @x3))
        (HasType @x7 (PulseCore.Semantics.post @u1 @u2 @x4 @x5)))
       (HasType
        (Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a @x3 @x4 @x5 @x6 @x7)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a @x3 @x4 @x5 @x6 @x7)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a))
  :named non_total_function_typing_Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a))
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
;;; Fact-ids: Name PulseCore.Semantics.__proj__Act__item__k; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-138,40); use=PulseCore.Semantics.fst(133,4-138,40)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=PulseCore.Semantics.fst(133,4-138,40); use=PulseCore.Semantics.fst(133,4-138,40)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x3 (PulseCore.Semantics.state @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (PulseCore.Semantics.__proj__Mkstate__item__pred @u0 @x3))
        (HasType @x6 (PulseCore.Semantics.post @u0 @u1 @x3 @x4))
        (HasType @x7 (Tm_refine_0d9045a140507851cf3260e4f727453c @u0 @u1 @u2 @x3 @x4 @x5 @x6)))
       (HasType
        (Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813 @x3 @x4 @x5 @x6 @x7)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813 @x3 @x4 @x5 @x6 @x7)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813))
  :named non_total_function_typing_Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813))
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
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.bind; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(52,8-59,48); use=PulseCore.PartialNondeterministicHoareStateMonad.fsti(59,12-59,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(52,8-59,48); use=PulseCore.PartialNondeterministicHoareStateMonad.fsti(59,12-59,48)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (Tm_type @u2))
        (HasType @x6 (Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 @x3 @u1 @x4 @u0))
        (HasType @x7 (Tm_arrow_188e938e0b17c6ab4b011bd2241afc94 @x3 @u1 @u2 @x4 @x5 @u0)))
       (HasType
        (Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 @x3 @x4 @x5 @x6 @x7)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 @x3 @x4 @x5 @x6 @x7)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6))
  :named non_total_function_typing_Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6))
; Typing for non-total arrows
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.hide_div; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(122,30-122,57); use=PulseCore.InstantiatedSemantics.fsti(122,30-122,57)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.InstantiatedSemantics.fsti(122,30-122,57); use=PulseCore.InstantiatedSemantics.fsti(122,30-122,57)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 PulseCore.InstantiatedSemantics.slprop)
        (HasType @x3 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0)))
       (HasType
        (Non_total_Tm_arrow_976a50cc1238854f0130c31a49f3bc6b @x1 @x2 @x3)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_976a50cc1238854f0130c31a49f3bc6b @x1 @x2 @x3)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_976a50cc1238854f0130c31a49f3bc6b.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_976a50cc1238854f0130c31a49f3bc6b))
  :named non_total_function_typing_Non_total_Tm_arrow_976a50cc1238854f0130c31a49f3bc6b))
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
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.IndirectionTheorySep.slprop))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.emp; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(23,4-23,7); use=PulseCore.InstantiatedSemantics.fsti(23,4-23,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (PulseCore.InstantiatedSemantics.emp @u0) PulseCore.InstantiatedSemantics.slprop)
    :pattern ((PulseCore.InstantiatedSemantics.emp @u0))
    :qid typing_PulseCore.InstantiatedSemantics.emp))
  :named typing_PulseCore.InstantiatedSemantics.emp))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.pure; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(24,4-24,8); use=PulseCore.InstantiatedSemantics.fsti(24,4-24,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.prop)
     (HasType (PulseCore.InstantiatedSemantics.pure @x0) PulseCore.InstantiatedSemantics.slprop))
    :pattern ((PulseCore.InstantiatedSemantics.pure @x0))
    :qid typing_PulseCore.InstantiatedSemantics.pure))
  :named typing_PulseCore.InstantiatedSemantics.pure))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (HasType
   PulseCore.InstantiatedSemantics.slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.InstantiatedSemantics.slprop))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_41c09600072919a3b02c3e3eb5e73cfa () Term)
; typing_Tm_abs_41c09600072919a3b02c3e3eb5e73cfa
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_41c09600072919a3b02c3e3eb5e73cfa Tm_arrow_98859ebce9b8a2c5d2e0037ed1d989a8)
  :named typing_Tm_abs_41c09600072919a3b02c3e3eb5e73cfa))
; interpretation_Tm_abs_41c09600072919a3b02c3e3eb5e73cfa
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(47,4-47,8); use=PulseCore.Atomic.fst(43,4-49,3)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_41c09600072919a3b02c3e3eb5e73cfa @x0) @x1)
     (Prims.eq2
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.InstantiatedSemantics.slprop
      @x0
      @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_41c09600072919a3b02c3e3eb5e73cfa @x0) @x1))
    :qid interpretation_Tm_abs_41c09600072919a3b02c3e3eb5e73cfa))
  :named interpretation_Tm_abs_41c09600072919a3b02c3e3eb5e73cfa))


; _: unit   -> squash (Calc.calc_pack [(fun x6 y7 -> x6 == y7 <: prop); fun x4 y5 -> x4 == y5 <: prop]           (I.pure p)           I.emp)
(declare-fun Tm_arrow_bce0a173467b1161c5720a90173696f0 (Term) Term)
; kinding_Tm_arrow_bce0a173467b1161c5720a90173696f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=PulseCore.Atomic.fst(43,4-49,3)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_bce0a173467b1161c5720a90173696f0 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_bce0a173467b1161c5720a90173696f0 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_bce0a173467b1161c5720a90173696f0))
  :named kinding_Tm_arrow_bce0a173467b1161c5720a90173696f0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=PulseCore.Atomic.fst(43,4-49,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_bce0a173467b1161c5720a90173696f0 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_bce0a173467b1161c5720a90173696f0 @x2)))
    :qid PulseCore.Atomic_pre_typing_Tm_arrow_bce0a173467b1161c5720a90173696f0))
  :named PulseCore.Atomic_pre_typing_Tm_arrow_bce0a173467b1161c5720a90173696f0))
; interpretation_Tm_arrow_bce0a173467b1161c5720a90173696f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=PulseCore.Atomic.fst(43,4-49,3)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bce0a173467b1161c5720a90173696f0 @x1))
     (and
      ;; def=FStar.Calc.fsti(75,6-75,36); use=PulseCore.Atomic.fst(43,4-49,3)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.unit)
         (HasType
          (ApplyTT @x0 @x2)
          (Prims.squash
           (FStar.Calc.calc_pack
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            PulseCore.InstantiatedSemantics.slprop
            (Prims.Cons
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (FStar.Preorder.relation
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              PulseCore.InstantiatedSemantics.slprop)
             Tm_abs_41c09600072919a3b02c3e3eb5e73cfa
             (Prims.Cons
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              (FStar.Preorder.relation
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               PulseCore.InstantiatedSemantics.slprop)
              Tm_abs_41c09600072919a3b02c3e3eb5e73cfa
              (Prims.Nil
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               (FStar.Preorder.relation
                (U_succ (U_succ (U_succ (U_succ U_zero))))
                PulseCore.InstantiatedSemantics.slprop))))
            (PulseCore.InstantiatedSemantics.pure @x1)
            (PulseCore.InstantiatedSemantics.emp Dummy_value)))))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Atomic_interpretation_Tm_arrow_bce0a173467b1161c5720a90173696f0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bce0a173467b1161c5720a90173696f0 @x1)))
    :qid PulseCore.Atomic_interpretation_Tm_arrow_bce0a173467b1161c5720a90173696f0))
  :named PulseCore.Atomic_interpretation_Tm_arrow_bce0a173467b1161c5720a90173696f0))
; Encoding query formula : forall (p: Prims.prop) (_: Prims.squash p).
;   (* - Could not prove post-condition *)
;   (forall (_: Prims.unit).
;       (* - Could not prove post-condition *)
;       forall (_: Prims.unit).
;         (* - Could not prove post-condition *)
;         forall (_: Prims.unit). (* - Could not prove post-condition *) p) /\
;   (forall (any_result:
;       (_: Prims.unit
;           -> Prims.squash (FStar.Calc.calc_pack [
;                     (fun x6 y7 -> x6 == y7 <: Prims.prop);
;                     fun x4 y5 -> x4 == y5 <: Prims.prop
;                   ]
;                   (PulseCore.InstantiatedSemantics.pure p)
;                   PulseCore.InstantiatedSemantics.emp))).
;       FStar.Range.labeled FStar.Calc.fsti(80,37-80,50)
;         "Could not prove that this calc-chain is compatible"
;         (forall (x: PulseCore.InstantiatedSemantics.slprop)
;             (y: PulseCore.InstantiatedSemantics.slprop).
;             (exists (w: PulseCore.InstantiatedSemantics.slprop).
;                 (exists (w: PulseCore.InstantiatedSemantics.slprop). x == w /\ w == w) /\ w == y) ==>
;             x == y))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pure_trivial’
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
      (and (HasType @x0 Prims.prop) (HasType @x1 (Prims.squash @x0)))
      ;; def=Prims.fst(427,77-427,89); use=PulseCore.Atomic.fst(43,4-49,3)
      (and
       ;; def=PulseCore.Atomic.fst(43,4-49,3); use=PulseCore.Atomic.fst(43,4-49,3)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Prims.unit)
          ;; def=PulseCore.Atomic.fst(43,4-49,3); use=PulseCore.Atomic.fst(43,4-49,3)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 Prims.unit)
             ;; def=PulseCore.Atomic.fst(43,4-49,3); use=PulseCore.Atomic.fst(43,4-49,3)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 Prims.unit)
                ;; def=PulseCore.Atomic.fst(41,18-41,19); use=PulseCore.Atomic.fst(45,36-45,38)
                (or
                 label_1
                 ;; def=PulseCore.Atomic.fst(41,18-41,19); use=PulseCore.Atomic.fst(45,29-45,30)
                 (Valid
                  ;; def=PulseCore.Atomic.fst(41,18-41,19); use=PulseCore.Atomic.fst(45,29-45,30)
                  @x0)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(43,4-49,3)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (Tm_arrow_bce0a173467b1161c5720a90173696f0 @x0))
          ;; def=FStar.Calc.fsti(43,4-43,55); use=FStar.Calc.fsti(43,4-43,55)
          (forall ((@x3 Term) (@x4 Term))
           (! (implies
             (and
              (HasType @x3 PulseCore.InstantiatedSemantics.slprop)
              (HasType @x4 PulseCore.InstantiatedSemantics.slprop)
              ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
              (exists ((@x5 Term))
               (! (and
                 (HasType @x5 PulseCore.InstantiatedSemantics.slprop)
                 ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                 (exists ((@x6 Term))
                  (! (and
                    (HasType @x6 PulseCore.InstantiatedSemantics.slprop)
                    ;; def=FStar.Calc.fsti(36,12-36,18); use=FStar.Calc.fsti(36,12-36,18)
                    (= @x3 @x6)
                    ;; def=PulseCore.Atomic.fst(45,4-45,8); use=PulseCore.Atomic.fst(43,4-49,3)
                    (= @x6 @x5))
                   :qid @query.7))
                 ;; def=PulseCore.Atomic.fst(47,4-47,8); use=PulseCore.Atomic.fst(43,4-49,3)
                 (= @x5 @x4))
                :qid @query.6)))
             ;; def=PulseCore.Atomic.fst(43,9-43,13); use=PulseCore.Atomic.fst(43,4-49,3)
             (or
              label_2
              ;; def=PulseCore.Atomic.fst(43,9-43,13); use=PulseCore.Atomic.fst(43,4-49,3)
              (= @x3 @x4)))
            :qid @query.5)))
         :qid @query.4))))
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

; QUERY ID: (PulseCore.Atomic.pure_trivial, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.InstantiatedSemantics.slprop).
;   (* - Could not prove post-condition *)
;   FStar.Range.labeled FStar.Calc.fsti(80,37-80,50)
;     "Could not prove that this calc-chain is compatible"
;     (forall (x: PulseCore.InstantiatedSemantics.slprop) (y: PulseCore.InstantiatedSemantics.slprop).
;         (exists (w: PulseCore.InstantiatedSemantics.slprop).
;             (exists (w: PulseCore.InstantiatedSemantics.slprop). x == w /\ w == w) /\ w == y) ==>
;         x == y)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let emp_unit_r’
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
      (HasType @x0 PulseCore.InstantiatedSemantics.slprop)
      ;; def=FStar.Calc.fsti(43,4-43,55); use=FStar.Calc.fsti(43,4-43,55)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 PulseCore.InstantiatedSemantics.slprop)
          (HasType @x2 PulseCore.InstantiatedSemantics.slprop)
          ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
          (exists ((@x3 Term))
           (! (and
             (HasType @x3 PulseCore.InstantiatedSemantics.slprop)
             ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
             (exists ((@x4 Term))
              (! (and
                (HasType @x4 PulseCore.InstantiatedSemantics.slprop)
                ;; def=FStar.Calc.fsti(36,12-36,18); use=FStar.Calc.fsti(36,12-36,18)
                (= @x1 @x4)
                ;; def=PulseCore.Atomic.fst(55,3-55,7); use=PulseCore.Atomic.fst(53,2-59,3)
                (= @x4 @x3))
               :qid @query.3))
             ;; def=PulseCore.Atomic.fst(57,3-57,7); use=PulseCore.Atomic.fst(53,2-59,3)
             (= @x3 @x2))
            :qid @query.2)))
         ;; def=PulseCore.Atomic.fst(53,7-53,11); use=PulseCore.Atomic.fst(53,2-59,3)
         (or
          label_1
          ;; def=PulseCore.Atomic.fst(53,7-53,11); use=PulseCore.Atomic.fst(53,2-59,3)
          (= @x1 @x2)))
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

; QUERY ID: (PulseCore.Atomic.emp_unit_r, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun Prims.l_True () Term)
; Constructor
(declare-fun PulseCore.Action.Atomic () Term)
; data constructor proxy: PulseCore.Action.Atomic
(declare-fun PulseCore.Action.Atomic@tok () Term)
; Constructor
(declare-fun PulseCore.Action.Ghost () Term)
; data constructor proxy: PulseCore.Action.Ghost
(declare-fun PulseCore.Action.Ghost@tok () Term)
(declare-fun PulseCore.Action.act (Universe Term Term Term Term Term) Term)
(declare-fun PulseCore.Action.emp_inames (Dummy_sort) Term)
(declare-fun PulseCore.Action.inames () Term)
; Constructor
(declare-fun PulseCore.Action.reifiability () Term)
(declare-fun PulseCore.IndirectionTheorySep.inames () Term)
(declare-fun PulseCore.IndirectionTheorySep.iref () Term)
(declare-fun PulseCore.InstantiatedSemantics.op_Star_Star (Term Term) Term)
(declare-fun Tm_abs_9b1008394355ef72e32497c6988aa568 (Term Universe Term Term) Term)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; Discriminator definition
(define-fun is-PulseCore.Action.Atomic ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 PulseCore.Action.Atomic)))
; Discriminator definition
(define-fun is-PulseCore.Action.Ghost ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 107) (= __@x0 PulseCore.Action.Ghost)))
; interpretation_Tm_arrow_b99b31520a19c12ff644a19b23356e25
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.op_exists_Star; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(26,18-26,45); use=PulseCore.InstantiatedSemantics.fsti(26,34-26,45)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u2))
     (and
      ;; def=PulseCore.InstantiatedSemantics.fsti(26,18-26,45); use=PulseCore.InstantiatedSemantics.fsti(26,34-26,45)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) PulseCore.InstantiatedSemantics.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_b99b31520a19c12ff644a19b23356e25.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u2)))
    :qid PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_b99b31520a19c12ff644a19b23356e25))
  :named PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_b99b31520a19c12ff644a19b23356e25))
; Assumption: PulseCore.Action.reifiability__uu___haseq
;;; Fact-ids: Name PulseCore.Action.reifiability__uu___haseq; Namespace PulseCore.Action
(assert
 (! (Valid (Prims.hasEq U_zero PulseCore.Action.reifiability))
  :named assumption_PulseCore.Action.reifiability__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (= 109 (Term_constr_id PulseCore.Action.Atomic))
  :named constructor_distinct_PulseCore.Action.Atomic))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (= 107 (Term_constr_id PulseCore.Action.Ghost))
  :named constructor_distinct_PulseCore.Action.Ghost))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (= 101 (Term_constr_id PulseCore.Action.reifiability))
  :named constructor_distinct_PulseCore.Action.reifiability))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(29,3-29,9); use=PulseCore.Action.fsti(29,3-29,9)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Action.Atomic PulseCore.Action.reifiability)
    :pattern ((HasTypeFuel @u0 PulseCore.Action.Atomic PulseCore.Action.reifiability))
    :qid data_typing_intro_PulseCore.Action.Atomic@tok))
  :named data_typing_intro_PulseCore.Action.Atomic@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(28,3-28,8); use=PulseCore.Action.fsti(28,3-28,8)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Action.Ghost PulseCore.Action.reifiability)
    :pattern ((HasTypeFuel @u0 PulseCore.Action.Ghost PulseCore.Action.reifiability))
    :qid data_typing_intro_PulseCore.Action.Ghost@tok))
  :named data_typing_intro_PulseCore.Action.Ghost@tok))
; equality for proxy
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (= PulseCore.Action.Atomic@tok PulseCore.Action.Atomic)
  :named equality_tok_PulseCore.Action.Atomic@tok))
; equality for proxy
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (= PulseCore.Action.Ghost@tok PulseCore.Action.Ghost)
  :named equality_tok_PulseCore.Action.Ghost@tok))
; Equation for PulseCore.Action.emp_inames
;;; Fact-ids: Name PulseCore.Action.emp_inames; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(39,4-39,14); use=PulseCore.Action.fsti(39,4-39,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=PulseCore.Action.fsti(39,4-39,14); use=PulseCore.Action.fsti(39,4-39,14)
     (PulseCore.Action.emp_inames @u0)
     (FStar.GhostSet.empty U_zero PulseCore.IndirectionTheorySep.iref))
    :pattern
     (;; def=PulseCore.Action.fsti(39,4-39,14); use=PulseCore.Action.fsti(39,4-39,14)
      (PulseCore.Action.emp_inames @u0))
    :qid equation_PulseCore.Action.emp_inames))
  :named equation_PulseCore.Action.emp_inames))
; Equation for PulseCore.Action.inames
;;; Fact-ids: Name PulseCore.Action.inames; Namespace PulseCore.Action
(assert
 (! (= PulseCore.Action.inames PulseCore.IndirectionTheorySep.inames)
  :named equation_PulseCore.Action.inames))
; Equation for PulseCore.IndirectionTheorySep.inames
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.inames; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (=
   PulseCore.IndirectionTheorySep.inames
   (FStar.GhostSet.set U_zero PulseCore.IndirectionTheorySep.iref))
  :named equation_PulseCore.IndirectionTheorySep.inames))
; inversion axiom
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(27,5-27,17); use=PulseCore.Action.fsti(27,5-27,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 PulseCore.Action.reifiability)
     (or (is-PulseCore.Action.Ghost @x1) (is-PulseCore.Action.Atomic @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 PulseCore.Action.reifiability))
    :qid fuel_guarded_inversion_PulseCore.Action.reifiability))
  :named fuel_guarded_inversion_PulseCore.Action.reifiability))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name PulseCore.Action.inames; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.inames (Tm_type U_zero))
  :named function_token_typing_PulseCore.Action.inames))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.inames; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.inames (Tm_type U_zero))
  :named function_token_typing_PulseCore.IndirectionTheorySep.inames))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.iref; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.iref (Tm_type U_zero))
  :named function_token_typing_PulseCore.IndirectionTheorySep.iref))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; interpretation_Tm_abs_9b1008394355ef72e32497c6988aa568
;;; Fact-ids: Name PulseCore.Atomic.return_eq'; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(64,16-64,39); use=PulseCore.Atomic.fst(64,16-64,39)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_9b1008394355ef72e32497c6988aa568 @x1 @u2 @x3 @x4) @x0)
     (PulseCore.InstantiatedSemantics.op_Star_Star
      (ApplyTT @x3 @x0)
      (PulseCore.InstantiatedSemantics.pure (Prims.eq2 @u2 @x1 @x0 @x4))))
    :pattern ((ApplyTT (Tm_abs_9b1008394355ef72e32497c6988aa568 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_9b1008394355ef72e32497c6988aa568))
  :named interpretation_Tm_abs_9b1008394355ef72e32497c6988aa568))
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.reifiability (Tm_type U_zero))
  :named kinding_PulseCore.Action.reifiability@tok))
; kinding_Tm_arrow_b99b31520a19c12ff644a19b23356e25
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.op_exists_Star; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(26,18-26,45); use=PulseCore.InstantiatedSemantics.fsti(26,34-26,45)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 @u1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 @u1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1))))
    :qid kinding_Tm_arrow_b99b31520a19c12ff644a19b23356e25))
  :named kinding_Tm_arrow_b99b31520a19c12ff644a19b23356e25))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(142,9-142,13); use=FStar.Tactics.V2.Derived.fst(142,9-142,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.empty; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(30,4-30,9); use=FStar.GhostSet.fsti(30,4-30,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.GhostSet.empty @u0 @x1) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.empty @u0 @x1))
    :qid typing_FStar.GhostSet.empty))
  :named typing_FStar.GhostSet.empty))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(21,4-21,7); use=FStar.GhostSet.fsti(21,4-21,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.GhostSet.set @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.GhostSet.set @u0 @x1))
    :qid typing_FStar.GhostSet.set))
  :named typing_FStar.GhostSet.set))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name PulseCore.Action.act; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(53,4-53,7); use=PulseCore.Action.fsti(53,4-53,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 PulseCore.Action.reifiability)
      (HasType @x3 PulseCore.Action.inames)
      (HasType @x4 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x5 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0)))
     (HasType
      (PulseCore.Action.act @u0 @x1 @x2 @x3 @x4 @x5)
      (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :pattern ((PulseCore.Action.act @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.Action.act))
  :named typing_PulseCore.Action.act))
; free var typing
;;; Fact-ids: Name PulseCore.Action.emp_inames; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(39,4-39,14); use=PulseCore.Action.fsti(39,4-39,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (PulseCore.Action.emp_inames @u0) PulseCore.Action.inames)
    :pattern ((PulseCore.Action.emp_inames @u0))
    :qid typing_PulseCore.Action.emp_inames))
  :named typing_PulseCore.Action.emp_inames))
; free var typing
;;; Fact-ids: Name PulseCore.Action.inames; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.inames (Tm_type U_zero)) :named typing_PulseCore.Action.inames))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.inames; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.inames (Tm_type U_zero))
  :named typing_PulseCore.IndirectionTheorySep.inames))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.iref; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.iref (Tm_type U_zero))
  :named typing_PulseCore.IndirectionTheorySep.iref))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.op_Star_Star; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(25,6-25,8); use=PulseCore.InstantiatedSemantics.fsti(25,6-25,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x1 PulseCore.InstantiatedSemantics.slprop))
     (HasType
      (PulseCore.InstantiatedSemantics.op_Star_Star @x0 @x1)
      PulseCore.InstantiatedSemantics.slprop))
    :pattern ((PulseCore.InstantiatedSemantics.op_Star_Star @x0 @x1))
    :qid typing_PulseCore.InstantiatedSemantics.op_Star_Star))
  :named typing_PulseCore.InstantiatedSemantics.op_Star_Star))
; typing_Tm_abs_9b1008394355ef72e32497c6988aa568
;;; Fact-ids: Name PulseCore.Atomic.return_eq'; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(64,16-64,39); use=PulseCore.Atomic.fst(64,16-64,39)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_9b1008394355ef72e32497c6988aa568 @x0 @u1 @x2 @x3)
     (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 @u1))
    :pattern ((Tm_abs_9b1008394355ef72e32497c6988aa568 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_9b1008394355ef72e32497c6988aa568))
  :named typing_Tm_abs_9b1008394355ef72e32497c6988aa568))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.Atomic@tok PulseCore.Action.reifiability)
  :named typing_tok_PulseCore.Action.Atomic@tok))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.Ghost@tok PulseCore.Action.reifiability)
  :named typing_tok_PulseCore.Action.Ghost@tok))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_eec1d6918645766a22994e6f218efa07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(52,9-52,24); use=PulseCore.Atomic.fst(73,2-73,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_eec1d6918645766a22994e6f218efa07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_eec1d6918645766a22994e6f218efa07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_eec1d6918645766a22994e6f218efa07))
  :named refinement_kinding_Tm_refine_eec1d6918645766a22994e6f218efa07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(52,9-52,24); use=PulseCore.Atomic.fst(73,2-73,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_eec1d6918645766a22994e6f218efa07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.Atomic.fst(52,9-52,24); use=PulseCore.Atomic.fst(73,2-73,12)
      (=
       (PulseCore.InstantiatedSemantics.op_Star_Star
        (ApplyTT @x2 @x3)
        (PulseCore.InstantiatedSemantics.emp Dummy_value))
       (ApplyTT @x2 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_eec1d6918645766a22994e6f218efa07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_eec1d6918645766a22994e6f218efa07))
  :named refinement_interpretation_Tm_refine_eec1d6918645766a22994e6f218efa07))
; haseq for Tm_refine_eec1d6918645766a22994e6f218efa07
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(52,9-52,24); use=PulseCore.Atomic.fst(73,2-73,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_eec1d6918645766a22994e6f218efa07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_eec1d6918645766a22994e6f218efa07 @x0 @x1))))
    :qid haseqTm_refine_eec1d6918645766a22994e6f218efa07))
  :named haseqTm_refine_eec1d6918645766a22994e6f218efa07))


(declare-fun Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(42,11-42,26); use=PulseCore.Atomic.fst(73,2-75,40)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.Atomic.fst(42,11-42,26); use=PulseCore.Atomic.fst(73,2-75,40)
      (=
       (PulseCore.InstantiatedSemantics.pure Prims.l_True)
       (PulseCore.InstantiatedSemantics.emp Dummy_value))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3))
    :qid refinement_interpretation_Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3))
  :named refinement_interpretation_Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3))
; haseq for Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_85d0de6261c851c1dfaa7d47c4789cf3))









; Encoding query formula : forall (a: Type)
;   (r: PulseCore.Action.reifiability)
;   (post: (_: a -> PulseCore.InstantiatedSemantics.slprop))
;   (x: a).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.squash (post x ** PulseCore.InstantiatedSemantics.emp == post x))
;     (any_result: Prims.squash (post x ** PulseCore.InstantiatedSemantics.emp == post x))
;     (b: Prims.squash Prims.l_True)
;     (any_result:
;     Prims.squash (PulseCore.InstantiatedSemantics.pure Prims.l_True ==
;         PulseCore.InstantiatedSemantics.emp))
;     (any_result:
;     Prims.squash (PulseCore.InstantiatedSemantics.pure Prims.l_True ==
;         PulseCore.InstantiatedSemantics.emp))
;     (return_val: Type).
;     return_val ==
;     PulseCore.Action.act a
;       r
;       PulseCore.Action.emp_inames
;       (post x ** PulseCore.InstantiatedSemantics.pure Prims.l_True)
;       (fun r -> post r ** PulseCore.InstantiatedSemantics.pure (r == x)) ==>
;     (forall (return_val: Type).
;         return_val ==
;         PulseCore.Action.act a
;           r
;           PulseCore.Action.emp_inames
;           (post x)
;           (fun r -> post r ** PulseCore.InstantiatedSemantics.pure (r == x)) ==>
;         PulseCore.Action.act a
;           r
;           PulseCore.Action.emp_inames
;           (post x ** PulseCore.InstantiatedSemantics.pure Prims.l_True)
;           (fun r -> post r ** PulseCore.InstantiatedSemantics.pure (r == x)) ==
;         PulseCore.Action.act a
;           r
;           PulseCore.Action.emp_inames
;           (post x)
;           (fun r -> post r ** PulseCore.InstantiatedSemantics.pure (r == x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let return_eq’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.Action.reifiability)
       (HasType @x2 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 a))
       (HasType @x3 @x0))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.Atomic.fst(73,2-75,40)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_eec1d6918645766a22994e6f218efa07 @x2 @x3))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(73,2-75,40)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 (Tm_refine_eec1d6918645766a22994e6f218efa07 @x2 @x3))
            ;; def=Prims.fst(381,28-381,49); use=PulseCore.Atomic.fst(73,2-75,40)
            (forall ((@x6 Term))
             (! (implies
               (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(73,2-75,40)
               (forall ((@x7 Term))
                (! (implies
                  (HasType @x7 Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3)
                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(73,2-75,40)
                  (forall ((@x8 Term))
                   (! (implies
                     (HasType @x8 Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3)
                     ;; def=Prims.fst(322,2-322,58); use=PulseCore.Atomic.fst(73,2-75,40)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType
                          @x9
                          (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) a)))
                         ;; def=Prims.fst(322,26-322,41); use=PulseCore.Atomic.fst(73,2-75,40)
                         (=
                          @x9
                          (PulseCore.Action.act
                           a
                           @x0
                           @x1
                           (PulseCore.Action.emp_inames Dummy_value)
                           (PulseCore.InstantiatedSemantics.op_Star_Star
                            (ApplyTT @x2 @x3)
                            (PulseCore.InstantiatedSemantics.pure Prims.l_True))
                           (Tm_abs_9b1008394355ef72e32497c6988aa568 @x0 a @x2 @x3))))
                        ;; def=Prims.fst(322,2-322,58); use=PulseCore.Atomic.fst(73,2-75,40)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType
                             @x10
                             (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) a)))
                            ;; def=Prims.fst(322,26-322,41); use=PulseCore.Atomic.fst(73,2-75,40)
                            (=
                             @x10
                             (PulseCore.Action.act
                              a
                              @x0
                              @x1
                              (PulseCore.Action.emp_inames Dummy_value)
                              (ApplyTT @x2 @x3)
                              (Tm_abs_9b1008394355ef72e32497c6988aa568 @x0 a @x2 @x3))))
                           ;; def=FStar.Pervasives.fsti(645,44-645,52); use=PulseCore.Atomic.fst(75,12-75,14)
                           (or
                            label_1
                            ;; def=FStar.Pervasives.fsti(645,44-645,52); use=PulseCore.Atomic.fst(75,12-75,14)
                            (=
                             (PulseCore.Action.act
                              a
                              @x0
                              @x1
                              (PulseCore.Action.emp_inames Dummy_value)
                              (PulseCore.InstantiatedSemantics.op_Star_Star
                               (ApplyTT @x2 @x3)
                               (PulseCore.InstantiatedSemantics.pure Prims.l_True))
                              (Tm_abs_9b1008394355ef72e32497c6988aa568 @x0 a @x2 @x3))
                             (PulseCore.Action.act
                              a
                              @x0
                              @x1
                              (PulseCore.Action.emp_inames Dummy_value)
                              (ApplyTT @x2 @x3)
                              (Tm_abs_9b1008394355ef72e32497c6988aa568 @x0 a @x2 @x3)))))
                          :qid @query.7)))
                       :qid @query.6)))
                    :qid @query.5)))
                 :qid @query.4)))
              :qid @query.3)))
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

; QUERY ID: (PulseCore.Atomic.return_eq, 1)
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
(declare-fun Prims.bool () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun
 PulseCore.Action.bind_atomic
 (Universe Universe Term Term Term Term Term Term Term Term Term Term)
 Term)
(declare-fun
 PulseCore.Action.bind_ghost
 (Universe Universe Term Term Term Term Term Term Term Term)
 Term)
(declare-fun PulseCore.Action.uu___is_Ghost (Term) Term)
(declare-fun PulseCore.Atomic.r_of_obs (Term) Term)
(declare-fun PulseCore.Atomic.stt_atomic (Universe Term Term Term Term Term) Term)
; Constructor
(declare-fun PulseCore.Observability.Neutral () Term)
; data constructor proxy: PulseCore.Observability.Neutral
(declare-fun PulseCore.Observability.Neutral@tok () Term)
; Constructor
(declare-fun PulseCore.Observability.Observable () Term)
; data constructor proxy: PulseCore.Observability.Observable
(declare-fun PulseCore.Observability.Observable@tok () Term)
(declare-fun PulseCore.Observability.at_most_one_observable (Term Term) Term)
(declare-fun PulseCore.Observability.join_obs (Term Term) Term)
; Constructor
(declare-fun PulseCore.Observability.observability () Term)
; x: a -> act b r2 opens (post1 x) post2
(declare-fun
 Tm_arrow_c665f6219856cecd9c078eec3efcb226
 (Term Universe Term Term Term Term Term Universe)
 Term)
; x: a -> act b Ghost opens (post1 x) post2
(declare-fun
 Tm_arrow_e189c324e7498ff3930d68fe5b1af6bc
 (Term Universe Term Term Term Term Universe)
 Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_ce61ea40b3b4c3b2ce914cd565489cde (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
(define-fun is-PulseCore.Observability.Neutral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 107) (= __@x0 PulseCore.Observability.Neutral)))
; Discriminator definition
(define-fun is-PulseCore.Observability.Observable ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 PulseCore.Observability.Observable)))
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
; interpretation_Tm_arrow_c665f6219856cecd9c078eec3efcb226
;;; Fact-ids: Name PulseCore.Action.bind_atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(79,7-86,46); use=PulseCore.Action.fsti(86,11-86,46)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c665f6219856cecd9c078eec3efcb226 @x1 @u2 @x3 @x4 @x5 @x6 @x7 @u8))
     (and
      ;; def=PulseCore.Action.fsti(79,7-86,46); use=PulseCore.Action.fsti(86,11-86,46)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 @x1)
         (HasType (ApplyTT @x0 @x9) (PulseCore.Action.act @u2 @x3 @x4 @x5 (ApplyTT @x6 @x9) @x7)))
        :pattern ((ApplyTT @x0 @x9))
        :qid PulseCore.Action_interpretation_Tm_arrow_c665f6219856cecd9c078eec3efcb226.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_c665f6219856cecd9c078eec3efcb226 @x1 @u2 @x3 @x4 @x5 @x6 @x7 @u8)))
    :qid PulseCore.Action_interpretation_Tm_arrow_c665f6219856cecd9c078eec3efcb226))
  :named PulseCore.Action_interpretation_Tm_arrow_c665f6219856cecd9c078eec3efcb226))
; interpretation_Tm_arrow_e189c324e7498ff3930d68fe5b1af6bc
;;; Fact-ids: Name PulseCore.Action.bind_ghost; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(70,7-75,49); use=PulseCore.Action.fsti(75,11-75,49)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e189c324e7498ff3930d68fe5b1af6bc @x1 @u2 @x3 @x4 @x5 @x6 @u7))
     (and
      ;; def=PulseCore.Action.fsti(70,7-75,49); use=PulseCore.Action.fsti(75,11-75,49)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 @x1)
         (HasType
          (ApplyTT @x0 @x8)
          (PulseCore.Action.act @u2 @x3 PulseCore.Action.Ghost@tok @x4 (ApplyTT @x5 @x8) @x6)))
        :pattern ((ApplyTT @x0 @x8))
        :qid PulseCore.Action_interpretation_Tm_arrow_e189c324e7498ff3930d68fe5b1af6bc.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_e189c324e7498ff3930d68fe5b1af6bc @x1 @u2 @x3 @x4 @x5 @x6 @u7)))
    :qid PulseCore.Action_interpretation_Tm_arrow_e189c324e7498ff3930d68fe5b1af6bc))
  :named PulseCore.Action_interpretation_Tm_arrow_e189c324e7498ff3930d68fe5b1af6bc))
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
; Assumption: PulseCore.Observability.observability__uu___haseq
;;; Fact-ids: Name PulseCore.Observability.observability__uu___haseq; Namespace PulseCore.Observability
(assert
 (! (Valid (Prims.hasEq U_zero PulseCore.Observability.observability))
  :named assumption_PulseCore.Observability.observability__uu___haseq))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (= 107 (Term_constr_id PulseCore.Observability.Neutral))
  :named constructor_distinct_PulseCore.Observability.Neutral))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (= 109 (Term_constr_id PulseCore.Observability.Observable))
  :named constructor_distinct_PulseCore.Observability.Observable))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (= 101 (Term_constr_id PulseCore.Observability.observability))
  :named constructor_distinct_PulseCore.Observability.observability))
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
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! ;; def=PulseCore.Observability.fst(32,4-32,11); use=PulseCore.Observability.fst(32,4-32,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Observability.Neutral PulseCore.Observability.observability)
    :pattern
     ((HasTypeFuel @u0 PulseCore.Observability.Neutral PulseCore.Observability.observability))
    :qid data_typing_intro_PulseCore.Observability.Neutral@tok))
  :named data_typing_intro_PulseCore.Observability.Neutral@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! ;; def=PulseCore.Observability.fst(33,4-33,14); use=PulseCore.Observability.fst(33,4-33,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Observability.Observable PulseCore.Observability.observability)
    :pattern
     ((HasTypeFuel @u0 PulseCore.Observability.Observable PulseCore.Observability.observability))
    :qid data_typing_intro_PulseCore.Observability.Observable@tok))
  :named data_typing_intro_PulseCore.Observability.Observable@tok))
; Discriminator equation
;;; Fact-ids: Name PulseCore.Action.uu___is_Ghost; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(28,3-28,8); use=PulseCore.Action.fsti(28,3-28,8)
  (forall ((@x0 Term))
   (! (= (PulseCore.Action.uu___is_Ghost @x0) (BoxBool (is-PulseCore.Action.Ghost @x0)))
    :pattern ((PulseCore.Action.uu___is_Ghost @x0))
    :qid disc_equation_PulseCore.Action.Ghost))
  :named disc_equation_PulseCore.Action.Ghost))
; equality for proxy
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (= PulseCore.Observability.Neutral@tok PulseCore.Observability.Neutral)
  :named equality_tok_PulseCore.Observability.Neutral@tok))
; equality for proxy
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (= PulseCore.Observability.Observable@tok PulseCore.Observability.Observable)
  :named equality_tok_PulseCore.Observability.Observable@tok))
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
; Equation for PulseCore.Atomic.r_of_obs
;;; Fact-ids: Name PulseCore.Atomic.r_of_obs; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(25,4-25,12); use=PulseCore.Atomic.fst(25,4-25,12)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.Atomic.r_of_obs @x0)
     (let ((@lb1 @x0))
      (ite
       (is-PulseCore.Observability.Neutral @lb1)
       PulseCore.Action.Ghost@tok
       PulseCore.Action.Atomic@tok)))
    :pattern ((PulseCore.Atomic.r_of_obs @x0))
    :qid equation_PulseCore.Atomic.r_of_obs))
  :named equation_PulseCore.Atomic.r_of_obs))
; Equation for PulseCore.Atomic.stt_atomic
;;; Fact-ids: Name PulseCore.Atomic.stt_atomic; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(29,4-29,14); use=PulseCore.Atomic.fst(29,4-29,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.Atomic.stt_atomic @u0 @x1 @x2 @x3 @x4 @x5)
     (PulseCore.Action.act @u0 @x1 (PulseCore.Atomic.r_of_obs @x2) @x3 @x4 @x5))
    :pattern ((PulseCore.Atomic.stt_atomic @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.Atomic.stt_atomic))
  :named equation_PulseCore.Atomic.stt_atomic))
; Equation for PulseCore.Observability.at_most_one_observable
;;; Fact-ids: Name PulseCore.Observability.at_most_one_observable; Namespace PulseCore.Observability
(assert
 (! ;; def=PulseCore.Observability.fst(35,4-35,26); use=PulseCore.Observability.fst(35,4-35,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.Observability.at_most_one_observable @x0 @x1)
     (let
       ((@lb2
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          PulseCore.Observability.observability
          PulseCore.Observability.observability
          @x0
          @x1)))
      (ite
       (and
        (is-PulseCore.Observability.Observable (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
        (is-PulseCore.Observability.Observable (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
       (BoxBool false)
       (BoxBool true))))
    :pattern ((PulseCore.Observability.at_most_one_observable @x0 @x1))
    :qid equation_PulseCore.Observability.at_most_one_observable))
  :named equation_PulseCore.Observability.at_most_one_observable))
; Equation for PulseCore.Observability.join_obs
;;; Fact-ids: Name PulseCore.Observability.join_obs; Namespace PulseCore.Observability
(assert
 (! ;; def=PulseCore.Observability.fst(40,4-40,12); use=PulseCore.Observability.fst(40,4-40,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.Observability.join_obs @x0 @x1)
     (let
       ((@lb2
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          PulseCore.Observability.observability
          PulseCore.Observability.observability
          @x0
          @x1)))
      (ite
       (and
        (is-PulseCore.Observability.Neutral (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
        (is-PulseCore.Observability.Neutral (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
       PulseCore.Observability.Neutral@tok
       PulseCore.Observability.Observable@tok)))
    :pattern ((PulseCore.Observability.join_obs @x0 @x1))
    :qid equation_PulseCore.Observability.join_obs))
  :named equation_PulseCore.Observability.join_obs))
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
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! ;; def=PulseCore.Observability.fst(31,5-31,18); use=PulseCore.Observability.fst(31,5-31,18)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 PulseCore.Observability.observability)
     (or (is-PulseCore.Observability.Neutral @x1) (is-PulseCore.Observability.Observable @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 PulseCore.Observability.observability))
    :qid fuel_guarded_inversion_PulseCore.Observability.observability))
  :named fuel_guarded_inversion_PulseCore.Observability.observability))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; haseq for Tm_refine_ce61ea40b3b4c3b2ce914cd565489cde
;;; Fact-ids: Name PulseCore.Action.bind_atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(82,5-82,55); use=PulseCore.Action.fsti(82,5-82,55)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ce61ea40b3b4c3b2ce914cd565489cde @x0)))
     (Valid (Prims.hasEq U_zero PulseCore.Action.reifiability)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ce61ea40b3b4c3b2ce914cd565489cde @x0))))
    :qid haseqTm_refine_ce61ea40b3b4c3b2ce914cd565489cde))
  :named haseqTm_refine_ce61ea40b3b4c3b2ce914cd565489cde))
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
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (HasType PulseCore.Observability.observability (Tm_type U_zero))
  :named kinding_PulseCore.Observability.observability@tok))
; kinding_Tm_arrow_c665f6219856cecd9c078eec3efcb226
;;; Fact-ids: Name PulseCore.Action.bind_atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(79,7-86,46); use=PulseCore.Action.fsti(86,11-86,46)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@u7 Universe))
   (! (HasType
     (Tm_arrow_c665f6219856cecd9c078eec3efcb226 @x0 @u1 @x2 @x3 @x4 @x5 @x6 @u7)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u1) @u7)))
    :pattern
     ((HasType
       (Tm_arrow_c665f6219856cecd9c078eec3efcb226 @x0 @u1 @x2 @x3 @x4 @x5 @x6 @u7)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u1) @u7))))
    :qid kinding_Tm_arrow_c665f6219856cecd9c078eec3efcb226))
  :named kinding_Tm_arrow_c665f6219856cecd9c078eec3efcb226))
; kinding_Tm_arrow_e189c324e7498ff3930d68fe5b1af6bc
;;; Fact-ids: Name PulseCore.Action.bind_ghost; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(70,7-75,49); use=PulseCore.Action.fsti(75,11-75,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (HasType
     (Tm_arrow_e189c324e7498ff3930d68fe5b1af6bc @x0 @u1 @x2 @x3 @x4 @x5 @u6)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u1) @u6)))
    :pattern
     ((HasType
       (Tm_arrow_e189c324e7498ff3930d68fe5b1af6bc @x0 @u1 @x2 @x3 @x4 @x5 @u6)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u1) @u6))))
    :qid kinding_Tm_arrow_e189c324e7498ff3930d68fe5b1af6bc))
  :named kinding_Tm_arrow_e189c324e7498ff3930d68fe5b1af6bc))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Action.bind_atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(82,5-82,55); use=PulseCore.Action.fsti(82,5-82,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ce61ea40b3b4c3b2ce914cd565489cde @x2))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.Action.reifiability)
      ;; def=PulseCore.Action.fsti(82,26-82,52); use=PulseCore.Action.fsti(82,26-82,52)
      (or
       ;; def=PulseCore.Action.fsti(82,26-82,37); use=PulseCore.Action.fsti(82,26-82,37)
       (= @x2 PulseCore.Action.Ghost@tok)
       ;; def=PulseCore.Action.fsti(82,41-82,52); use=PulseCore.Action.fsti(82,41-82,52)
       (= @x1 PulseCore.Action.Ghost@tok))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ce61ea40b3b4c3b2ce914cd565489cde @x2)))
    :qid refinement_interpretation_Tm_refine_ce61ea40b3b4c3b2ce914cd565489cde))
  :named refinement_interpretation_Tm_refine_ce61ea40b3b4c3b2ce914cd565489cde))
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
;;; Fact-ids: Name PulseCore.Action.bind_atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(82,5-82,55); use=PulseCore.Action.fsti(82,5-82,55)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ce61ea40b3b4c3b2ce914cd565489cde @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ce61ea40b3b4c3b2ce914cd565489cde @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ce61ea40b3b4c3b2ce914cd565489cde))
  :named refinement_kinding_Tm_refine_ce61ea40b3b4c3b2ce914cd565489cde))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name PulseCore.Action.bind_atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(78,4-78,15); use=PulseCore.Action.fsti(78,4-78,15)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 PulseCore.Action.reifiability)
      (HasType @x5 (Tm_refine_ce61ea40b3b4c3b2ce914cd565489cde @x4))
      (HasType @x6 PulseCore.Action.inames)
      (HasType @x7 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x8 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x2 @u0))
      (HasType @x9 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x3 @u1))
      (HasType @x10 (PulseCore.Action.act @u0 @x2 @x4 @x6 @x7 @x8))
      (HasType @x11 (Tm_arrow_c665f6219856cecd9c078eec3efcb226 @x2 @u1 @x3 @x5 @x6 @x8 @x9 @u0)))
     (HasType
      (PulseCore.Action.bind_atomic @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)
      (PulseCore.Action.act @u1 @x3 PulseCore.Action.Atomic@tok @x6 @x7 @x9)))
    :pattern ((PulseCore.Action.bind_atomic @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid typing_PulseCore.Action.bind_atomic))
  :named typing_PulseCore.Action.bind_atomic))
; free var typing
;;; Fact-ids: Name PulseCore.Action.bind_ghost; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(69,4-69,14); use=PulseCore.Action.fsti(69,4-69,14)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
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
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 PulseCore.Action.inames)
      (HasType @x5 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x6 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x2 @u0))
      (HasType @x7 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x3 @u1))
      (HasType @x8 (PulseCore.Action.act @u0 @x2 PulseCore.Action.Ghost@tok @x4 @x5 @x6))
      (HasType @x9 (Tm_arrow_e189c324e7498ff3930d68fe5b1af6bc @x2 @u1 @x3 @x4 @x6 @x7 @u0)))
     (HasType
      (PulseCore.Action.bind_ghost @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (PulseCore.Action.act @u1 @x3 PulseCore.Action.Ghost@tok @x4 @x5 @x7)))
    :pattern ((PulseCore.Action.bind_ghost @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid typing_PulseCore.Action.bind_ghost))
  :named typing_PulseCore.Action.bind_ghost))
; free var typing
;;; Fact-ids: Name PulseCore.Action.uu___is_Ghost; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(28,3-28,8); use=PulseCore.Action.fsti(28,3-28,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.Action.reifiability)
     (HasType (PulseCore.Action.uu___is_Ghost @x0) Prims.bool))
    :pattern ((PulseCore.Action.uu___is_Ghost @x0))
    :qid typing_PulseCore.Action.uu___is_Ghost))
  :named typing_PulseCore.Action.uu___is_Ghost))
; free var typing
;;; Fact-ids: Name PulseCore.Atomic.r_of_obs; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(25,4-25,12); use=PulseCore.Atomic.fst(25,4-25,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.Observability.observability)
     (HasType (PulseCore.Atomic.r_of_obs @x0) PulseCore.Action.reifiability))
    :pattern ((PulseCore.Atomic.r_of_obs @x0))
    :qid typing_PulseCore.Atomic.r_of_obs))
  :named typing_PulseCore.Atomic.r_of_obs))
; free var typing
;;; Fact-ids: Name PulseCore.Atomic.stt_atomic; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(29,4-29,14); use=PulseCore.Atomic.fst(29,4-29,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 PulseCore.Observability.observability)
      (HasType @x3 PulseCore.Action.inames)
      (HasType @x4 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x5 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0)))
     (HasType
      (PulseCore.Atomic.stt_atomic @u0 @x1 @x2 @x3 @x4 @x5)
      (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :pattern ((PulseCore.Atomic.stt_atomic @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.Atomic.stt_atomic))
  :named typing_PulseCore.Atomic.stt_atomic))
; free var typing
;;; Fact-ids: Name PulseCore.Observability.at_most_one_observable; Namespace PulseCore.Observability
(assert
 (! ;; def=PulseCore.Observability.fst(35,4-35,26); use=PulseCore.Observability.fst(35,4-35,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.Observability.observability)
      (HasType @x1 PulseCore.Observability.observability))
     (HasType (PulseCore.Observability.at_most_one_observable @x0 @x1) Prims.bool))
    :pattern ((PulseCore.Observability.at_most_one_observable @x0 @x1))
    :qid typing_PulseCore.Observability.at_most_one_observable))
  :named typing_PulseCore.Observability.at_most_one_observable))
; free var typing
;;; Fact-ids: Name PulseCore.Observability.join_obs; Namespace PulseCore.Observability
(assert
 (! ;; def=PulseCore.Observability.fst(40,4-40,12); use=PulseCore.Observability.fst(40,4-40,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.Observability.observability)
      (HasType @x1 PulseCore.Observability.observability))
     (HasType (PulseCore.Observability.join_obs @x0 @x1) PulseCore.Observability.observability))
    :pattern ((PulseCore.Observability.join_obs @x0 @x1))
    :qid typing_PulseCore.Observability.join_obs))
  :named typing_PulseCore.Observability.join_obs))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (HasType PulseCore.Observability.Neutral@tok PulseCore.Observability.observability)
  :named typing_tok_PulseCore.Observability.Neutral@tok))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (HasType PulseCore.Observability.Observable@tok PulseCore.Observability.observability)
  :named typing_tok_PulseCore.Observability.Observable@tok))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7837ff59b79ee9d5dab13aceba32e6d9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(89,4-89,62); use=PulseCore.Atomic.fst(89,4-89,62)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_7837ff59b79ee9d5dab13aceba32e6d9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7837ff59b79ee9d5dab13aceba32e6d9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7837ff59b79ee9d5dab13aceba32e6d9))
  :named refinement_kinding_Tm_refine_7837ff59b79ee9d5dab13aceba32e6d9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(89,4-89,62); use=PulseCore.Atomic.fst(89,4-89,62)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7837ff59b79ee9d5dab13aceba32e6d9 @x2))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.Observability.observability)
      ;; def=PulseCore.Atomic.fst(89,27-89,59); use=PulseCore.Atomic.fst(89,27-89,59)
      (BoxBool_proj_0 (PulseCore.Observability.at_most_one_observable @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7837ff59b79ee9d5dab13aceba32e6d9 @x2)))
    :qid refinement_interpretation_Tm_refine_7837ff59b79ee9d5dab13aceba32e6d9))
  :named refinement_interpretation_Tm_refine_7837ff59b79ee9d5dab13aceba32e6d9))
; haseq for Tm_refine_7837ff59b79ee9d5dab13aceba32e6d9
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(89,4-89,62); use=PulseCore.Atomic.fst(89,4-89,62)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7837ff59b79ee9d5dab13aceba32e6d9 @x0)))
     (Valid (Prims.hasEq U_zero PulseCore.Observability.observability)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7837ff59b79ee9d5dab13aceba32e6d9 @x0))))
    :qid haseqTm_refine_7837ff59b79ee9d5dab13aceba32e6d9))
  :named haseqTm_refine_7837ff59b79ee9d5dab13aceba32e6d9))


; x: a -> stt_atomic b opens (post1 x) post2
(declare-fun
 Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1
 (Term Universe Term Term Term Term Term Universe)
 Term)
; kinding_Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(86,6-95,56); use=PulseCore.Atomic.fst(95,11-95,56)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@u7 Universe))
   (! (HasType
     (Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1 @x0 @u1 @x2 @x3 @x4 @x5 @x6 @u7)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u1) @u7)))
    :pattern
     ((HasType
       (Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1 @x0 @u1 @x2 @x3 @x4 @x5 @x6 @u7)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u1) @u7))))
    :qid kinding_Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1))
  :named kinding_Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(86,6-95,56); use=PulseCore.Atomic.fst(95,11-95,56)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@u9 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1 @x2 @u3 @x4 @x5 @x6 @x7 @x8 @u9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1 @x2 @u3 @x4 @x5 @x6 @x7 @x8 @u9)))
    :qid PulseCore.Atomic_pre_typing_Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1))
  :named PulseCore.Atomic_pre_typing_Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1))
; interpretation_Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(86,6-95,56); use=PulseCore.Atomic.fst(95,11-95,56)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1 @x1 @u2 @x3 @x4 @x5 @x6 @x7 @u8))
     (and
      ;; def=PulseCore.Atomic.fst(86,6-95,56); use=PulseCore.Atomic.fst(95,11-95,56)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 @x1)
         (HasType
          (ApplyTT @x0 @x9)
          (PulseCore.Atomic.stt_atomic @u2 @x3 @x4 @x5 (ApplyTT @x6 @x9) @x7)))
        :pattern ((ApplyTT @x0 @x9))
        :qid PulseCore.Atomic_interpretation_Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1 @x1 @u2 @x3 @x4 @x5 @x6 @x7 @u8)))
    :qid PulseCore.Atomic_interpretation_Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1))
  :named PulseCore.Atomic_interpretation_Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1))

(declare-fun Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Action.fsti(82,5-82,55); use=PulseCore.Atomic.fst(98,18-98,29)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1))
  :named refinement_kinding_Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Action.fsti(82,5-82,55); use=PulseCore.Atomic.fst(98,18-98,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1 @x2))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.Action.reifiability)
      ;; def=PulseCore.Action.fsti(82,26-82,52); use=PulseCore.Atomic.fst(98,18-98,29)
      (or
       ;; def=PulseCore.Action.fsti(82,26-82,37); use=PulseCore.Atomic.fst(98,18-98,29)
       (= (PulseCore.Atomic.r_of_obs @x2) PulseCore.Action.Ghost@tok)
       ;; def=PulseCore.Action.fsti(82,41-82,52); use=PulseCore.Atomic.fst(98,18-98,29)
       (= @x1 PulseCore.Action.Ghost@tok))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1 @x2)))
    :qid refinement_interpretation_Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1))
  :named refinement_interpretation_Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1))
; haseq for Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Action.fsti(82,5-82,55); use=PulseCore.Atomic.fst(98,18-98,29)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1 @x0)))
     (Valid (Prims.hasEq U_zero PulseCore.Action.reifiability)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1 @x0))))
    :qid haseqTm_refine_cf921107a0c2846fd22c2d96dcc49ce1))
  :named haseqTm_refine_cf921107a0c2846fd22c2d96dcc49ce1))

; Encoding query formula : forall (a: Type) (b: Type) (obs1: PulseCore.Observability.observability)
;   (obs2:
;   PulseCore.Observability.observability{PulseCore.Observability.at_most_one_observable obs1 obs2})
;   (opens: PulseCore.Action.inames) (pre1: PulseCore.InstantiatedSemantics.slprop)
;   (post1: (_: a -> PulseCore.InstantiatedSemantics.slprop))
;   (post2: (_: b -> PulseCore.InstantiatedSemantics.slprop))
;   (e1: PulseCore.Atomic.stt_atomic a opens pre1 post1)
;   (e2: (x: a -> PulseCore.Atomic.stt_atomic b opens (post1 x) post2)).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (PulseCore.Atomic.stt_atomic b opens pre1 post2)).
;     (forall (x: PulseCore.Atomic.stt_atomic b opens pre1 post2). {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (~(Ghost? (PulseCore.Atomic.r_of_obs obs1, PulseCore.Atomic.r_of_obs obs2)._1 &&
;         Ghost? (PulseCore.Atomic.r_of_obs obs1, PulseCore.Atomic.r_of_obs obs2)._2) /\
;       ~(Ghost? (PulseCore.Atomic.r_of_obs obs1, PulseCore.Atomic.r_of_obs obs2)._1) /\
;       ~(Ghost? (PulseCore.Atomic.r_of_obs obs1, PulseCore.Atomic.r_of_obs obs2)._2) ==>
;       Prims.l_False) /\
;     ((PulseCore.Atomic.r_of_obs obs1,
;       PulseCore.Atomic.r_of_obs obs2) ==
;       (PulseCore.Action.Ghost,
;       PulseCore.Action.Ghost) ==>
;       PulseCore.Atomic.r_of_obs obs1 == PulseCore.Action.Ghost /\
;       (forall (any_result: PulseCore.Atomic.stt_atomic a opens pre1 post1).
;           e1 == any_result ==>
;           (forall (x: a). PulseCore.Atomic.r_of_obs obs2 == PulseCore.Action.Ghost) /\
;           (forall (any_result: (x: a -> PulseCore.Atomic.stt_atomic b opens (post1 x) post2)).
;               e2 == any_result ==>
;               (forall (any_result: PulseCore.Action.act b PulseCore.Action.Ghost opens pre1 post2).
;                   PulseCore.Action.bind_ghost e1 e2 == any_result ==>
;                   PulseCore.Action.Ghost ==
;                   PulseCore.Atomic.r_of_obs (PulseCore.Observability.join_obs obs1 obs2))))) /\
;     (~(Ghost? (PulseCore.Atomic.r_of_obs obs1, PulseCore.Atomic.r_of_obs obs2)._1 &&
;         Ghost? (PulseCore.Atomic.r_of_obs obs1, PulseCore.Atomic.r_of_obs obs2)._2) ==>
;       (forall (b: PulseCore.Action.reifiability).
;           (PulseCore.Atomic.r_of_obs obs1,
;           PulseCore.Atomic.r_of_obs obs2) ==
;           (PulseCore.Action.Ghost,
;           b) ==>
;           (PulseCore.Atomic.r_of_obs obs1 == PulseCore.Action.Ghost \/
;             PulseCore.Atomic.r_of_obs obs2 == PulseCore.Action.Ghost) /\
;           (forall (return_val:
;               r2:
;               PulseCore.Action.reifiability
;                 { PulseCore.Atomic.r_of_obs obs1 == PulseCore.Action.Ghost \/
;                   r2 == PulseCore.Action.Ghost }).
;               return_val == PulseCore.Atomic.r_of_obs obs2 ==>
;               (forall (any_result: PulseCore.Action.act b PulseCore.Action.Atomic opens pre1 post2).
;                   PulseCore.Action.bind_atomic e1 e2 == any_result ==>
;                   PulseCore.Action.Atomic ==
;                   PulseCore.Atomic.r_of_obs (PulseCore.Observability.join_obs obs1 obs2)))) /\
;       (~(Ghost? (PulseCore.Atomic.r_of_obs obs1, PulseCore.Atomic.r_of_obs obs2)._1) ==>
;         (forall (b: PulseCore.Action.reifiability).
;             (PulseCore.Atomic.r_of_obs obs1,
;             PulseCore.Atomic.r_of_obs obs2) ==
;             (b,
;             PulseCore.Action.Ghost) ==>
;             (PulseCore.Atomic.r_of_obs obs1 == PulseCore.Action.Ghost \/
;               PulseCore.Atomic.r_of_obs obs2 == PulseCore.Action.Ghost) /\
;             (forall (return_val:
;                 r2:
;                 PulseCore.Action.reifiability
;                   { PulseCore.Atomic.r_of_obs obs1 == PulseCore.Action.Ghost \/
;                     r2 == PulseCore.Action.Ghost }).
;                 return_val == PulseCore.Atomic.r_of_obs obs2 ==>
;                 (forall (any_result:
;                     PulseCore.Action.act b PulseCore.Action.Atomic opens pre1 post2).
;                     PulseCore.Action.bind_atomic e1 e2 == any_result ==>
;                     PulseCore.Action.Atomic ==
;                     PulseCore.Atomic.r_of_obs (PulseCore.Observability.join_obs obs1 obs2))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bind_atomic’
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
   (forall
     ((@x0 Term)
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Tm_type b))
       (HasType @x2 PulseCore.Observability.observability)
       (HasType @x3 (Tm_refine_7837ff59b79ee9d5dab13aceba32e6d9 @x2))
       (HasType @x4 PulseCore.Action.inames)
       (HasType @x5 PulseCore.InstantiatedSemantics.slprop)
       (HasType @x6 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 a))
       (HasType @x7 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 b))
       (HasType @x8 (PulseCore.Atomic.stt_atomic a @x0 @x2 @x4 @x5 @x6))
       (HasType @x9 (Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1 @x0 b @x1 @x3 @x4 @x6 @x7 a)))
      (forall ((@x10 Term))
       (! (implies
         (and
          (HasType
           @x10
           (Prims.pure_post
            (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) b)
            (PulseCore.Atomic.stt_atomic
             b
             @x1
             (PulseCore.Observability.join_obs @x2 @x3)
             @x4
             @x5
             @x7)))
          ;; def=Prims.fst(368,29-368,90); use=PulseCore.Atomic.fst(96,2-99,35)
          (forall ((@x11 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=PulseCore.Atomic.fst(96,2-99,35)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=PulseCore.Atomic.fst(96,2-99,35)
             (ApplyTT @x10 @x11))
            :pattern ((ApplyTT @x10 @x11))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.Atomic.fst(96,2-99,35)
         (and
          (implies
           ;; def=PulseCore.Atomic.fst(97,4-99,12); use=PulseCore.Atomic.fst(97,4-99,12)
           (and
            ;; def=PulseCore.Atomic.fst(97,4-97,16); use=PulseCore.Atomic.fst(97,4-97,16)
            (not
             ;; def=PulseCore.Atomic.fst(97,4-97,16); use=PulseCore.Atomic.fst(97,4-97,16)
             (and
              (BoxBool_proj_0
               (PulseCore.Action.uu___is_Ghost
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 U_zero
                 PulseCore.Action.reifiability
                 PulseCore.Action.reifiability
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  U_zero
                  PulseCore.Action.reifiability
                  PulseCore.Action.reifiability
                  (PulseCore.Atomic.r_of_obs @x2)
                  (PulseCore.Atomic.r_of_obs @x3)))))
              (BoxBool_proj_0
               (PulseCore.Action.uu___is_Ghost
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 U_zero
                 U_zero
                 PulseCore.Action.reifiability
                 PulseCore.Action.reifiability
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  U_zero
                  PulseCore.Action.reifiability
                  PulseCore.Action.reifiability
                  (PulseCore.Atomic.r_of_obs @x2)
                  (PulseCore.Atomic.r_of_obs @x3)))))))
            ;; def=PulseCore.Atomic.fst(98,4-98,12); use=PulseCore.Atomic.fst(98,4-98,12)
            (not
             ;; def=PulseCore.Atomic.fst(98,4-98,12); use=PulseCore.Atomic.fst(98,4-98,12)
             (BoxBool_proj_0
              (PulseCore.Action.uu___is_Ghost
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                U_zero
                U_zero
                PulseCore.Action.reifiability
                PulseCore.Action.reifiability
                (FStar.Pervasives.Native.Mktuple2
                 U_zero
                 U_zero
                 PulseCore.Action.reifiability
                 PulseCore.Action.reifiability
                 (PulseCore.Atomic.r_of_obs @x2)
                 (PulseCore.Atomic.r_of_obs @x3))))))
            ;; def=PulseCore.Atomic.fst(99,4-99,12); use=PulseCore.Atomic.fst(99,4-99,12)
            (not
             ;; def=PulseCore.Atomic.fst(99,4-99,12); use=PulseCore.Atomic.fst(99,4-99,12)
             (BoxBool_proj_0
              (PulseCore.Action.uu___is_Ghost
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                U_zero
                U_zero
                PulseCore.Action.reifiability
                PulseCore.Action.reifiability
                (FStar.Pervasives.Native.Mktuple2
                 U_zero
                 U_zero
                 PulseCore.Action.reifiability
                 PulseCore.Action.reifiability
                 (PulseCore.Atomic.r_of_obs @x2)
                 (PulseCore.Atomic.r_of_obs @x3)))))))
           label_1)
          (implies
           ;; def=PulseCore.Atomic.fst(96,8-97,16); use=PulseCore.Atomic.fst(96,8-97,16)
           (=
            (FStar.Pervasives.Native.Mktuple2
             U_zero
             U_zero
             PulseCore.Action.reifiability
             PulseCore.Action.reifiability
             (PulseCore.Atomic.r_of_obs @x2)
             (PulseCore.Atomic.r_of_obs @x3))
            (FStar.Pervasives.Native.Mktuple2
             U_zero
             U_zero
             PulseCore.Action.reifiability
             PulseCore.Action.reifiability
             PulseCore.Action.Ghost@tok
             PulseCore.Action.Ghost@tok))
           ;; def=Prims.fst(427,77-427,89); use=PulseCore.Atomic.fst(96,2-99,35)
           (and
            ;; def=PulseCore.Action.fsti(74,14-74,19); use=PulseCore.Atomic.fst(97,33-97,35)
            (or
             label_2
             ;; def=PulseCore.Action.fsti(74,14-74,19); use=PulseCore.Atomic.fst(97,33-97,35)
             (= (PulseCore.Atomic.r_of_obs @x2) PulseCore.Action.Ghost@tok))
            ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(96,2-99,35)
            (forall ((@x11 Term))
             (! (implies
               (and
                (HasType @x11 (PulseCore.Atomic.stt_atomic a @x0 @x2 @x4 @x5 @x6))
                ;; def=PulseCore.Action.fsti(74,6-74,7); use=PulseCore.Atomic.fst(96,2-99,35)
                (= @x8 @x11))
               ;; def=Prims.fst(427,77-427,89); use=PulseCore.Atomic.fst(96,2-99,35)
               (and
                ;; def=PulseCore.Atomic.fst(97,36-97,38); use=PulseCore.Atomic.fst(97,36-97,38)
                (forall ((@x12 Term))
                 (! (implies
                   (HasType @x12 @x0)
                   ;; def=PulseCore.Action.fsti(75,22-75,27); use=PulseCore.Atomic.fst(97,36-97,38)
                   (or
                    label_3
                    ;; def=PulseCore.Action.fsti(75,22-75,27); use=PulseCore.Atomic.fst(97,36-97,38)
                    (= (PulseCore.Atomic.r_of_obs @x3) PulseCore.Action.Ghost@tok)))
                  :qid @query.4))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(96,2-99,35)
                (forall ((@x12 Term))
                 (! (implies
                   (and
                    (HasType
                     @x12
                     (Tm_arrow_d746ea6ddb21d2c986806d9a6e8dcfc1 @x0 b @x1 @x3 @x4 @x6 @x7 a))
                    ;; def=PulseCore.Action.fsti(75,6-75,7); use=PulseCore.Atomic.fst(96,2-99,35)
                    (= @x9 @x12))
                   ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(96,2-99,35)
                   (forall ((@x13 Term))
                    (! (implies
                      (and
                       (HasType
                        @x13
                        (PulseCore.Action.act b @x1 PulseCore.Action.Ghost@tok @x4 @x5 @x7))
                       ;; def=PulseCore.Atomic.fsti(64,2-64,53); use=PulseCore.Atomic.fst(96,2-99,35)
                       (= (PulseCore.Action.bind_ghost a b @x0 @x1 @x4 @x5 @x6 @x7 @x8 @x9) @x13))
                      ;; def=PulseCore.Atomic.fst(30,10-30,24); use=PulseCore.Atomic.fst(97,20-97,38)
                      (or
                       label_4
                       ;; def=PulseCore.Atomic.fst(30,10-30,24); use=PulseCore.Atomic.fst(97,20-97,38)
                       (=
                        PulseCore.Action.Ghost@tok
                        (PulseCore.Atomic.r_of_obs (PulseCore.Observability.join_obs @x2 @x3)))))
                     :qid @query.6)))
                  :qid @query.5))))
              :qid @query.3))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=PulseCore.Atomic.fst(96,2-99,35)
           (not
            ;; def=PulseCore.Atomic.fst(97,4-97,16); use=PulseCore.Atomic.fst(97,4-97,16)
            (and
             (BoxBool_proj_0
              (PulseCore.Action.uu___is_Ghost
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                U_zero
                U_zero
                PulseCore.Action.reifiability
                PulseCore.Action.reifiability
                (FStar.Pervasives.Native.Mktuple2
                 U_zero
                 U_zero
                 PulseCore.Action.reifiability
                 PulseCore.Action.reifiability
                 (PulseCore.Atomic.r_of_obs @x2)
                 (PulseCore.Atomic.r_of_obs @x3)))))
             (BoxBool_proj_0
              (PulseCore.Action.uu___is_Ghost
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                U_zero
                U_zero
                PulseCore.Action.reifiability
                PulseCore.Action.reifiability
                (FStar.Pervasives.Native.Mktuple2
                 U_zero
                 U_zero
                 PulseCore.Action.reifiability
                 PulseCore.Action.reifiability
                 (PulseCore.Atomic.r_of_obs @x2)
                 (PulseCore.Atomic.r_of_obs @x3)))))))
           ;; def=Prims.fst(355,2-355,39); use=PulseCore.Atomic.fst(96,2-99,35)
           (and
            ;; def=Prims.fst(381,28-381,49); use=PulseCore.Atomic.fst(96,2-99,35)
            (forall ((@x11 Term))
             (! (implies
               (and
                (HasType @x11 PulseCore.Action.reifiability)
                ;; def=PulseCore.Atomic.fst(96,8-98,12); use=PulseCore.Atomic.fst(96,8-98,12)
                (=
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  U_zero
                  PulseCore.Action.reifiability
                  PulseCore.Action.reifiability
                  (PulseCore.Atomic.r_of_obs @x2)
                  (PulseCore.Atomic.r_of_obs @x3))
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  U_zero
                  PulseCore.Action.reifiability
                  PulseCore.Action.reifiability
                  PulseCore.Action.Ghost@tok
                  @x11)))
               ;; def=Prims.fst(427,77-427,89); use=PulseCore.Atomic.fst(96,2-99,35)
               (and
                ;; def=PulseCore.Action.fsti(82,26-82,52); use=PulseCore.Atomic.fst(30,10-30,24)
                (or
                 label_5
                 ;; def=PulseCore.Action.fsti(82,26-82,37); use=PulseCore.Atomic.fst(96,2-99,35)
                 (= (PulseCore.Atomic.r_of_obs @x2) PulseCore.Action.Ghost@tok)
                 ;; def=PulseCore.Action.fsti(82,41-82,52); use=PulseCore.Atomic.fst(96,2-99,35)
                 (= (PulseCore.Atomic.r_of_obs @x3) PulseCore.Action.Ghost@tok))
                ;; def=Prims.fst(322,2-322,58); use=PulseCore.Atomic.fst(96,2-99,35)
                (forall ((@x12 Term))
                 (! (implies
                   (and
                    (HasType @x12 (Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1 @x2))
                    ;; def=Prims.fst(322,26-322,41); use=PulseCore.Atomic.fst(96,2-99,35)
                    (= @x12 (PulseCore.Atomic.r_of_obs @x3)))
                   ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(96,2-99,35)
                   (forall ((@x13 Term))
                    (! (implies
                      (and
                       (HasType
                        @x13
                        (PulseCore.Action.act b @x1 PulseCore.Action.Atomic@tok @x4 @x5 @x7))
                       ;; def=PulseCore.Atomic.fsti(64,2-64,53); use=PulseCore.Atomic.fst(96,2-99,35)
                       (=
                        (PulseCore.Action.bind_atomic
                         a
                         b
                         @x0
                         @x1
                         (PulseCore.Atomic.r_of_obs @x2)
                         (PulseCore.Atomic.r_of_obs @x3)
                         @x4
                         @x5
                         @x6
                         @x7
                         @x8
                         @x9)
                        @x13))
                      ;; def=PulseCore.Atomic.fst(30,10-30,24); use=PulseCore.Atomic.fst(98,16-98,35)
                      (or
                       label_6
                       ;; def=PulseCore.Atomic.fst(30,10-30,24); use=PulseCore.Atomic.fst(98,16-98,35)
                       (=
                        PulseCore.Action.Atomic@tok
                        (PulseCore.Atomic.r_of_obs (PulseCore.Observability.join_obs @x2 @x3)))))
                     :qid @query.9)))
                  :qid @query.8))))
              :qid @query.7))
            (implies
             ;; def=Prims.fst(355,19-355,21); use=PulseCore.Atomic.fst(96,2-99,35)
             (not
              ;; def=PulseCore.Atomic.fst(98,4-98,12); use=PulseCore.Atomic.fst(98,4-98,12)
              (BoxBool_proj_0
               (PulseCore.Action.uu___is_Ghost
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 U_zero
                 PulseCore.Action.reifiability
                 PulseCore.Action.reifiability
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  U_zero
                  PulseCore.Action.reifiability
                  PulseCore.Action.reifiability
                  (PulseCore.Atomic.r_of_obs @x2)
                  (PulseCore.Atomic.r_of_obs @x3))))))
             ;; def=Prims.fst(381,28-381,49); use=PulseCore.Atomic.fst(96,2-99,35)
             (forall ((@x11 Term))
              (! (implies
                (and
                 (HasType @x11 PulseCore.Action.reifiability)
                 ;; def=PulseCore.Atomic.fst(96,8-99,12); use=PulseCore.Atomic.fst(96,8-99,12)
                 (=
                  (FStar.Pervasives.Native.Mktuple2
                   U_zero
                   U_zero
                   PulseCore.Action.reifiability
                   PulseCore.Action.reifiability
                   (PulseCore.Atomic.r_of_obs @x2)
                   (PulseCore.Atomic.r_of_obs @x3))
                  (FStar.Pervasives.Native.Mktuple2
                   U_zero
                   U_zero
                   PulseCore.Action.reifiability
                   PulseCore.Action.reifiability
                   @x11
                   PulseCore.Action.Ghost@tok)))
                ;; def=Prims.fst(427,77-427,89); use=PulseCore.Atomic.fst(96,2-99,35)
                (and
                 ;; def=PulseCore.Action.fsti(82,26-82,52); use=PulseCore.Atomic.fst(30,10-30,24)
                 (or
                  label_7
                  ;; def=PulseCore.Action.fsti(82,26-82,37); use=PulseCore.Atomic.fst(96,2-99,35)
                  (= (PulseCore.Atomic.r_of_obs @x2) PulseCore.Action.Ghost@tok)
                  ;; def=PulseCore.Action.fsti(82,41-82,52); use=PulseCore.Atomic.fst(96,2-99,35)
                  (= (PulseCore.Atomic.r_of_obs @x3) PulseCore.Action.Ghost@tok))
                 ;; def=Prims.fst(322,2-322,58); use=PulseCore.Atomic.fst(96,2-99,35)
                 (forall ((@x12 Term))
                  (! (implies
                    (and
                     (HasType @x12 (Tm_refine_cf921107a0c2846fd22c2d96dcc49ce1 @x2))
                     ;; def=Prims.fst(322,26-322,41); use=PulseCore.Atomic.fst(96,2-99,35)
                     (= @x12 (PulseCore.Atomic.r_of_obs @x3)))
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(96,2-99,35)
                    (forall ((@x13 Term))
                     (! (implies
                       (and
                        (HasType
                         @x13
                         (PulseCore.Action.act b @x1 PulseCore.Action.Atomic@tok @x4 @x5 @x7))
                        ;; def=PulseCore.Atomic.fsti(64,2-64,53); use=PulseCore.Atomic.fst(96,2-99,35)
                        (=
                         (PulseCore.Action.bind_atomic
                          a
                          b
                          @x0
                          @x1
                          (PulseCore.Atomic.r_of_obs @x2)
                          (PulseCore.Atomic.r_of_obs @x3)
                          @x4
                          @x5
                          @x6
                          @x7
                          @x8
                          @x9)
                         @x13))
                       ;; def=PulseCore.Atomic.fst(30,10-30,24); use=PulseCore.Atomic.fst(99,16-99,35)
                       (or
                        label_8
                        ;; def=PulseCore.Atomic.fst(30,10-30,24); use=PulseCore.Atomic.fst(99,16-99,35)
                        (=
                         PulseCore.Action.Atomic@tok
                         (PulseCore.Atomic.r_of_obs (PulseCore.Observability.join_obs @x2 @x3)))))
                      :qid @query.12)))
                   :qid @query.11))))
               :qid @query.10)))))))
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

; QUERY ID: (PulseCore.Atomic.bind_atomic, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Action.lift_ghost_atomic (Universe Term Term Term Term Term) Term)
(declare-fun PulseCore.Action.uu___is_Atomic (Term) Term)
; Discriminator equation
;;; Fact-ids: Name PulseCore.Action.uu___is_Atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(29,3-29,9); use=PulseCore.Action.fsti(29,3-29,9)
  (forall ((@x0 Term))
   (! (= (PulseCore.Action.uu___is_Atomic @x0) (BoxBool (is-PulseCore.Action.Atomic @x0)))
    :pattern ((PulseCore.Action.uu___is_Atomic @x0))
    :qid disc_equation_PulseCore.Action.Atomic))
  :named disc_equation_PulseCore.Action.Atomic))
; free var typing
;;; Fact-ids: Name PulseCore.Action.lift_ghost_atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(97,4-97,21); use=PulseCore.Action.fsti(97,4-97,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x3 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0))
      (HasType @x4 PulseCore.Action.inames)
      (HasType @x5 (PulseCore.Action.act @u0 @x1 PulseCore.Action.Ghost@tok @x4 @x2 @x3)))
     (HasType
      (PulseCore.Action.lift_ghost_atomic @u0 @x1 @x2 @x3 @x4 @x5)
      (PulseCore.Action.act @u0 @x1 PulseCore.Action.Atomic@tok @x4 @x2 @x3)))
    :pattern ((PulseCore.Action.lift_ghost_atomic @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.Action.lift_ghost_atomic))
  :named typing_PulseCore.Action.lift_ghost_atomic))
; free var typing
;;; Fact-ids: Name PulseCore.Action.uu___is_Atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(29,3-29,9); use=PulseCore.Action.fsti(29,3-29,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.Action.reifiability)
     (HasType (PulseCore.Action.uu___is_Atomic @x0) Prims.bool))
    :pattern ((PulseCore.Action.uu___is_Atomic @x0))
    :qid typing_PulseCore.Action.uu___is_Atomic))
  :named typing_PulseCore.Action.uu___is_Atomic))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (obs: PulseCore.Observability.observability)
;   (obs': PulseCore.Observability.observability)
;   (opens: PulseCore.Action.inames)
;   (pre: PulseCore.InstantiatedSemantics.slprop)
;   (post: (_: a -> PulseCore.InstantiatedSemantics.slprop))
;   (e: PulseCore.Atomic.stt_atomic a opens pre post).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (PulseCore.Atomic.stt_atomic a opens pre post)).
;     (forall (x: PulseCore.Atomic.stt_atomic a opens pre post). {:pattern Prims.guard_free (k x)} k x
;     ) ==>
;     ((PulseCore.Atomic.r_of_obs obs,
;       PulseCore.Atomic.r_of_obs obs') ==
;       (PulseCore.Action.Ghost,
;       PulseCore.Action.Atomic) ==>
;       PulseCore.Atomic.r_of_obs obs == PulseCore.Action.Ghost /\
;       (forall (any_result: PulseCore.Atomic.stt_atomic a opens pre post).
;           e == any_result ==>
;           (forall (any_result: PulseCore.Action.act a PulseCore.Action.Atomic opens pre post).
;               PulseCore.Action.lift_ghost_atomic e == any_result ==>
;               PulseCore.Action.Atomic ==
;               PulseCore.Atomic.r_of_obs (PulseCore.Observability.join_obs obs obs')))) /\
;     (~(Ghost? (PulseCore.Atomic.r_of_obs obs, PulseCore.Atomic.r_of_obs obs')._1 &&
;         Atomic? (PulseCore.Atomic.r_of_obs obs, PulseCore.Atomic.r_of_obs obs')._2) ==>
;       (forall (b: PulseCore.Action.reifiability & PulseCore.Action.reifiability).
;           (PulseCore.Atomic.r_of_obs obs, PulseCore.Atomic.r_of_obs obs') == b ==>
;           PulseCore.Atomic.r_of_obs obs ==
;           PulseCore.Atomic.r_of_obs (PulseCore.Observability.join_obs obs obs')))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lift_observability’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.Observability.observability)
       (HasType @x2 PulseCore.Observability.observability)
       (HasType @x3 PulseCore.Action.inames)
       (HasType @x4 PulseCore.InstantiatedSemantics.slprop)
       (HasType @x5 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 a))
       (HasType @x6 (PulseCore.Atomic.stt_atomic a @x0 @x1 @x3 @x4 @x5)))
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType
           @x7
           (Prims.pure_post
            (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) a)
            (PulseCore.Atomic.stt_atomic
             a
             @x0
             (PulseCore.Observability.join_obs @x1 @x2)
             @x3
             @x4
             @x5)))
          ;; def=Prims.fst(368,29-368,90); use=PulseCore.Atomic.fst(108,2-110,10)
          (forall ((@x8 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=PulseCore.Atomic.fst(108,2-110,10)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=PulseCore.Atomic.fst(108,2-110,10)
             (ApplyTT @x7 @x8))
            :pattern ((ApplyTT @x7 @x8))
            :qid @query.2)))
         ;; def=Prims.fst(355,2-355,39); use=PulseCore.Atomic.fst(108,2-110,10)
         (and
          (implies
           ;; def=PulseCore.Atomic.fst(108,8-109,17); use=PulseCore.Atomic.fst(108,8-109,17)
           (=
            (FStar.Pervasives.Native.Mktuple2
             U_zero
             U_zero
             PulseCore.Action.reifiability
             PulseCore.Action.reifiability
             (PulseCore.Atomic.r_of_obs @x1)
             (PulseCore.Atomic.r_of_obs @x2))
            (FStar.Pervasives.Native.Mktuple2
             U_zero
             U_zero
             PulseCore.Action.reifiability
             PulseCore.Action.reifiability
             PulseCore.Action.Ghost@tok
             PulseCore.Action.Atomic@tok))
           ;; def=Prims.fst(427,77-427,89); use=PulseCore.Atomic.fst(108,2-110,10)
           (and
            ;; def=PulseCore.Action.fsti(102,13-102,18); use=PulseCore.Atomic.fst(109,41-109,42)
            (or
             label_1
             ;; def=PulseCore.Action.fsti(102,13-102,18); use=PulseCore.Atomic.fst(109,41-109,42)
             (= (PulseCore.Atomic.r_of_obs @x1) PulseCore.Action.Ghost@tok))
            ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(108,2-110,10)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 (PulseCore.Atomic.stt_atomic a @x0 @x1 @x3 @x4 @x5))
                ;; def=PulseCore.Action.fsti(102,5-102,6); use=PulseCore.Atomic.fst(108,2-110,10)
                (= @x6 @x8))
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(108,2-110,10)
               (forall ((@x9 Term))
                (! (implies
                  (and
                   (HasType @x9 (PulseCore.Action.act a @x0 PulseCore.Action.Atomic@tok @x3 @x4 @x5))
                   ;; def=PulseCore.Atomic.fsti(73,2-73,50); use=PulseCore.Atomic.fst(108,2-110,10)
                   (= (PulseCore.Action.lift_ghost_atomic a @x0 @x4 @x5 @x3 @x6) @x9))
                  ;; def=PulseCore.Atomic.fst(30,10-30,24); use=PulseCore.Atomic.fst(109,21-109,42)
                  (or
                   label_2
                   ;; def=PulseCore.Atomic.fst(30,10-30,24); use=PulseCore.Atomic.fst(109,21-109,42)
                   (=
                    PulseCore.Action.Atomic@tok
                    (PulseCore.Atomic.r_of_obs (PulseCore.Observability.join_obs @x1 @x2)))))
                 :qid @query.4)))
              :qid @query.3))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=PulseCore.Atomic.fst(108,2-110,10)
           (not
            ;; def=PulseCore.Atomic.fst(109,4-109,17); use=PulseCore.Atomic.fst(109,4-109,17)
            (and
             (BoxBool_proj_0
              (PulseCore.Action.uu___is_Ghost
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                U_zero
                U_zero
                PulseCore.Action.reifiability
                PulseCore.Action.reifiability
                (FStar.Pervasives.Native.Mktuple2
                 U_zero
                 U_zero
                 PulseCore.Action.reifiability
                 PulseCore.Action.reifiability
                 (PulseCore.Atomic.r_of_obs @x1)
                 (PulseCore.Atomic.r_of_obs @x2)))))
             (BoxBool_proj_0
              (PulseCore.Action.uu___is_Atomic
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                U_zero
                U_zero
                PulseCore.Action.reifiability
                PulseCore.Action.reifiability
                (FStar.Pervasives.Native.Mktuple2
                 U_zero
                 U_zero
                 PulseCore.Action.reifiability
                 PulseCore.Action.reifiability
                 (PulseCore.Atomic.r_of_obs @x1)
                 (PulseCore.Atomic.r_of_obs @x2)))))))
           ;; def=Prims.fst(381,28-381,49); use=PulseCore.Atomic.fst(108,2-110,10)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType
                @x8
                (FStar.Pervasives.Native.tuple2
                 U_zero
                 U_zero
                 PulseCore.Action.reifiability
                 PulseCore.Action.reifiability))
               ;; def=PulseCore.Atomic.fst(108,8-110,5); use=PulseCore.Atomic.fst(108,8-110,5)
               (=
                (FStar.Pervasives.Native.Mktuple2
                 U_zero
                 U_zero
                 PulseCore.Action.reifiability
                 PulseCore.Action.reifiability
                 (PulseCore.Atomic.r_of_obs @x1)
                 (PulseCore.Atomic.r_of_obs @x2))
                @x8))
              ;; def=PulseCore.Atomic.fst(30,10-30,24); use=PulseCore.Atomic.fst(110,9-110,10)
              (or
               label_3
               ;; def=PulseCore.Atomic.fst(30,10-30,24); use=PulseCore.Atomic.fst(110,9-110,10)
               (=
                (PulseCore.Atomic.r_of_obs @x1)
                (PulseCore.Atomic.r_of_obs (PulseCore.Observability.join_obs @x1 @x2)))))
             :qid @query.5)))))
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

; QUERY ID: (PulseCore.Atomic.lift_observability, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.slprop_equiv (Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.slprop_post_equiv (Universe Term Term Term) Term)
(declare-fun Tm_abs_7aa10f93113c1b84a68c37a69c020daf (Term Universe Term Term) Term)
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
; Equation for PulseCore.InstantiatedSemantics.slprop_post_equiv
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_post_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(96,4-96,21); use=PulseCore.InstantiatedSemantics.fsti(96,4-96,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x1 @u0 @x2 @x3)))
    :pattern ((PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3))
    :qid defn_equation_PulseCore.InstantiatedSemantics.slprop_post_equiv))
  :named defn_equation_PulseCore.InstantiatedSemantics.slprop_post_equiv))
; Equation for PulseCore.InstantiatedSemantics.slprop_post_equiv
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_post_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(96,4-96,21); use=PulseCore.InstantiatedSemantics.fsti(96,4-96,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3))
     ;; def=PulseCore.InstantiatedSemantics.fsti(98,2-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,2-98,36)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=PulseCore.InstantiatedSemantics.fsti(98,12-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,12-98,36)
        (Valid
         ;; def=PulseCore.InstantiatedSemantics.fsti(98,12-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,12-98,36)
         (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x2 @x4) (ApplyTT @x3 @x4))))
       :qid equation_PulseCore.InstantiatedSemantics.slprop_post_equiv.1)))
    :pattern ((PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.InstantiatedSemantics.slprop_post_equiv))
  :named equation_PulseCore.InstantiatedSemantics.slprop_post_equiv))
; interpretation_Tm_abs_7aa10f93113c1b84a68c37a69c020daf
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_post_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(98,2-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,2-98,36)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x1 @u2 @x3 @x4) @x0)
     (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x3 @x0) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_7aa10f93113c1b84a68c37a69c020daf))
  :named interpretation_Tm_abs_7aa10f93113c1b84a68c37a69c020daf))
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
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_post_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(98,2-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,2-98,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x1 @u0 @x2 @x3)))
     ;; def=PulseCore.InstantiatedSemantics.fsti(98,2-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,2-98,36)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=PulseCore.InstantiatedSemantics.fsti(98,12-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,12-98,36)
        (Valid
         ;; def=PulseCore.InstantiatedSemantics.fsti(98,12-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,12-98,36)
         (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x2 @x4) (ApplyTT @x3 @x4))))
       :qid l_quant_interp_a91f8eca7beb8ab42fdd4028904ee7b2.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_a91f8eca7beb8ab42fdd4028904ee7b2))
  :named l_quant_interp_a91f8eca7beb8ab42fdd4028904ee7b2))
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
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(51,4-51,16); use=PulseCore.InstantiatedSemantics.fsti(51,4-51,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x1 PulseCore.InstantiatedSemantics.slprop))
     (HasType (PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x1) Prims.prop))
    :pattern ((PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x1))
    :qid typing_PulseCore.InstantiatedSemantics.slprop_equiv))
  :named typing_PulseCore.InstantiatedSemantics.slprop_equiv))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_post_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(96,4-96,21); use=PulseCore.InstantiatedSemantics.fsti(96,4-96,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0))
      (HasType @x3 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0)))
     (HasType (PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.InstantiatedSemantics.slprop_post_equiv))
  :named typing_PulseCore.InstantiatedSemantics.slprop_post_equiv))
; typing_Tm_abs_7aa10f93113c1b84a68c37a69c020daf
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_post_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(98,2-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,2-98,36)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_7aa10f93113c1b84a68c37a69c020daf))
  :named typing_Tm_abs_7aa10f93113c1b84a68c37a69c020daf))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type) (obs: PulseCore.Observability.observability) (opens: PulseCore.Action.inames)
;   (pre1: PulseCore.InstantiatedSemantics.slprop) (pre2: PulseCore.InstantiatedSemantics.slprop)
;   (post1: (_: a -> PulseCore.InstantiatedSemantics.slprop))
;   (post2: (_: a -> PulseCore.InstantiatedSemantics.slprop))
;   (pf1: Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv pre1 pre2))
;   (pf2: Prims.squash (PulseCore.InstantiatedSemantics.slprop_post_equiv post1 post2))
;   (e: PulseCore.Atomic.stt_atomic a opens pre1 post1).
;   (* - Could not prove post-condition *)
;   PulseCore.InstantiatedSemantics.slprop_equiv pre1 pre2 /\
;   (forall (any_result: PulseCore.InstantiatedSemantics.slprop).
;       pre2 == any_result ==>
;       (forall (x: a). PulseCore.InstantiatedSemantics.slprop_equiv (post1 x) (post2 x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sub_atomic’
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
   (forall
     ((@x0 Term)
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.Observability.observability)
       (HasType @x2 PulseCore.Action.inames)
       (HasType @x3 PulseCore.InstantiatedSemantics.slprop)
       (HasType @x4 PulseCore.InstantiatedSemantics.slprop)
       (HasType @x5 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 a))
       (HasType @x6 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 a))
       (HasType @x7 (Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv @x3 @x4)))
       (HasType @x8 (Prims.squash (PulseCore.InstantiatedSemantics.slprop_post_equiv a @x0 @x5 @x6)))
       (HasType @x9 (PulseCore.Atomic.stt_atomic a @x0 @x1 @x2 @x3 @x5)))
      ;; def=Prims.fst(427,77-427,89); use=PulseCore.Atomic.fst(145,2-145,20)
      (and
       ;; def=PulseCore.Action.fsti(120,19-120,40); use=PulseCore.Atomic.fst(145,8-145,12)
       (or
        label_1
        ;; def=PulseCore.Action.fsti(120,19-120,40); use=PulseCore.Atomic.fst(145,8-145,12)
        (Valid
         ;; def=PulseCore.Action.fsti(120,19-120,40); use=PulseCore.Atomic.fst(145,8-145,12)
         (PulseCore.InstantiatedSemantics.slprop_equiv @x3 @x4)))
       ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(145,2-145,20)
       (forall ((@x10 Term))
        (! (implies
          (and
           (HasType @x10 PulseCore.InstantiatedSemantics.slprop)
           ;; def=PulseCore.Action.fsti(120,5-120,9); use=PulseCore.Atomic.fst(145,2-145,20)
           (= @x4 @x10))
          ;; def=PulseCore.Action.fsti(121,25-121,66); use=PulseCore.Atomic.fst(145,13-145,18)
          (forall ((@x11 Term))
           (! (implies
             (HasType @x11 @x0)
             ;; def=PulseCore.Action.fsti(121,35-121,66); use=PulseCore.Atomic.fst(145,13-145,18)
             (or
              label_2
              ;; def=PulseCore.Action.fsti(121,35-121,66); use=PulseCore.Atomic.fst(145,13-145,18)
              (Valid
               ;; def=PulseCore.Action.fsti(121,35-121,66); use=PulseCore.Atomic.fst(145,13-145,18)
               (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x5 @x11) (ApplyTT @x6 @x11)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Atomic.sub_atomic, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.equal (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.subset (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.union (Universe Term Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun PulseCore.Action.inames_subset (Term Term) Term)
(declare-fun Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 (Term Universe Term Term) Term)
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
; Equation for FStar.GhostSet.subset
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,5-43,11); use=FStar.GhostSet.fsti(43,5-43,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.GhostSet.subset @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u0 @x2 @x3)))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid defn_equation_FStar.GhostSet.subset))
  :named defn_equation_FStar.GhostSet.subset))
; Equation for FStar.GhostSet.subset
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,5-43,11); use=FStar.GhostSet.fsti(43,5-43,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (FStar.GhostSet.subset @u0 @x1 @x2 @x3))
     ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(43,62-43,70); use=FStar.GhostSet.fsti(43,62-43,70)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
        ;; def=FStar.GhostSet.fsti(43,75-43,83); use=FStar.GhostSet.fsti(43,75-43,83)
        (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
       :qid equation_FStar.GhostSet.subset.1)))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid equation_FStar.GhostSet.subset))
  :named equation_FStar.GhostSet.subset))
; Equation for PulseCore.Action.inames_subset
;;; Fact-ids: Name PulseCore.Action.inames_subset; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(44,4-44,17); use=PulseCore.Action.fsti(44,4-44,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.Action.inames_subset @x0 @x1)
     (FStar.GhostSet.subset U_zero PulseCore.IndirectionTheorySep.iref @x0 @x1))
    :pattern ((PulseCore.Action.inames_subset @x0 @x1))
    :qid equation_PulseCore.Action.inames_subset))
  :named equation_PulseCore.Action.inames_subset))
; interpretation_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.GhostSet.mem @u2 @x1 @x0 @x3))
      (Prims.b2t (FStar.GhostSet.mem @u2 @x1 @x0 @x4))))
    :pattern ((ApplyTT (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665))
  :named interpretation_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u0 @x2 @x3)))
     ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(43,62-43,70); use=FStar.GhostSet.fsti(43,62-43,70)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
        ;; def=FStar.GhostSet.fsti(43,75-43,83); use=FStar.GhostSet.fsti(43,75-43,83)
        (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
       :qid l_quant_interp_18fe556641080ba484831879e13990b0.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_18fe556641080ba484831879e13990b0))
  :named l_quant_interp_18fe556641080ba484831879e13990b0))
; Lemma: FStar.GhostSet.lemma_equal_elim
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_elim; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(97,14-97,27); use=FStar.GhostSet.fsti(97,14-97,27)
      (Valid
       ;; def=FStar.GhostSet.fsti(97,14-97,27); use=FStar.GhostSet.fsti(97,14-97,27)
       (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
     ;; def=FStar.GhostSet.fsti(98,14-98,24); use=FStar.GhostSet.fsti(98,14-98,24)
     (= @x2 @x3))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_elim))
  :named lemma_FStar.GhostSet.lemma_equal_elim))
; Lemma: FStar.GhostSet.lemma_equal_intro
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_intro; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(92,15-92,46); use=FStar.GhostSet.fsti(92,15-92,46)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(92,26-92,45); use=FStar.GhostSet.fsti(92,26-92,45)
         (= (FStar.GhostSet.mem @u0 @x1 @x4 @x2) (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
        :qid lemma_FStar.GhostSet.lemma_equal_intro.1)))
     ;; def=FStar.GhostSet.fsti(93,13-93,26); use=FStar.GhostSet.fsti(93,13-93,26)
     (Valid
      ;; def=FStar.GhostSet.fsti(93,13-93,26); use=FStar.GhostSet.fsti(93,13-93,26)
      (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_intro))
  :named lemma_FStar.GhostSet.lemma_equal_intro))
; Lemma: FStar.GhostSet.lemma_equal_refl
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_refl; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(102,14-102,24); use=FStar.GhostSet.fsti(102,14-102,24)
      (= @x2 @x3))
     ;; def=FStar.GhostSet.fsti(103,14-103,27); use=FStar.GhostSet.fsti(103,14-103,27)
     (Valid
      ;; def=FStar.GhostSet.fsti(103,14-103,27); use=FStar.GhostSet.fsti(103,14-103,27)
      (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_refl))
  :named lemma_FStar.GhostSet.lemma_equal_refl))
; Lemma: FStar.GhostSet.mem_subset
;;; Fact-ids: Name FStar.GhostSet.mem_subset; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(72,13-72,46); use=FStar.GhostSet.fsti(72,13-72,46)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          ;; def=FStar.GhostSet.fsti(72,24-72,32); use=FStar.GhostSet.fsti(72,24-72,32)
          (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
         ;; def=FStar.GhostSet.fsti(72,37-72,45); use=FStar.GhostSet.fsti(72,37-72,45)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
        :qid lemma_FStar.GhostSet.mem_subset.1)))
     ;; def=FStar.GhostSet.fsti(73,12-73,26); use=FStar.GhostSet.fsti(73,12-73,26)
     (Valid
      ;; def=FStar.GhostSet.fsti(73,12-73,26); use=FStar.GhostSet.fsti(73,12-73,26)
      (FStar.GhostSet.subset @u0 @x1 @x2 @x3)))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.mem_subset))
  :named lemma_FStar.GhostSet.mem_subset))
; Lemma: FStar.GhostSet.mem_union
;;; Fact-ids: Name FStar.GhostSet.mem_union; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      (HasType @x4 (FStar.GhostSet.set @u0 @x1)))
     ;; def=FStar.GhostSet.fsti(58,12-58,58); use=FStar.GhostSet.fsti(58,12-58,58)
     (=
      (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.union @u0 @x1 @x3 @x4))
      (Prims.op_BarBar (FStar.GhostSet.mem @u0 @x1 @x2 @x3) (FStar.GhostSet.mem @u0 @x1 @x2 @x4))))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.union @u0 @x1 @x3 @x4)))
    :qid lemma_FStar.GhostSet.mem_union))
  :named lemma_FStar.GhostSet.mem_union))
; Lemma: FStar.GhostSet.subset_mem
;;; Fact-ids: Name FStar.GhostSet.subset_mem; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(77,13-77,27); use=FStar.GhostSet.fsti(77,13-77,27)
      (Valid
       ;; def=FStar.GhostSet.fsti(77,13-77,27); use=FStar.GhostSet.fsti(77,13-77,27)
       (FStar.GhostSet.subset @u0 @x1 @x2 @x3)))
     ;; def=FStar.GhostSet.fsti(78,12-78,45); use=FStar.GhostSet.fsti(78,12-78,45)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(78,23-78,31); use=FStar.GhostSet.fsti(78,23-78,31)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
        ;; def=FStar.GhostSet.fsti(78,36-78,44); use=FStar.GhostSet.fsti(78,36-78,44)
        (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
       :qid lemma_FStar.GhostSet.subset_mem.1)))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.subset_mem))
  :named lemma_FStar.GhostSet.subset_mem))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.equal; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(23,4-23,9); use=FStar.GhostSet.fsti(23,4-23,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.equal @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.equal))
  :named typing_FStar.GhostSet.equal))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.mem; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(27,4-27,7); use=FStar.GhostSet.fsti(27,4-27,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.mem @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.mem))
  :named typing_FStar.GhostSet.mem))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,5-43,11); use=FStar.GhostSet.fsti(43,5-43,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.subset @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.subset))
  :named typing_FStar.GhostSet.subset))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.union; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(32,4-32,9); use=FStar.GhostSet.fsti(32,4-32,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.union @u0 @x1 @x2 @x3) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.union @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.union))
  :named typing_FStar.GhostSet.union))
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
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_BarBar @x0 @x1) Prims.bool))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid typing_Prims.op_BarBar))
  :named typing_Prims.op_BarBar))
; free var typing
;;; Fact-ids: Name PulseCore.Action.inames_subset; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(44,4-44,17); use=PulseCore.Action.fsti(44,4-44,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 PulseCore.Action.inames) (HasType @x1 PulseCore.Action.inames))
     (HasType (PulseCore.Action.inames_subset @x0 @x1) Prims.prop))
    :pattern ((PulseCore.Action.inames_subset @x0 @x1))
    :qid typing_PulseCore.Action.inames_subset))
  :named typing_PulseCore.Action.inames_subset))
; typing_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665))
  :named typing_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (obs: PulseCore.Observability.observability)
;   (opens1: PulseCore.Action.inames)
;   (opens2: PulseCore.Action.inames)
;   (pre: PulseCore.InstantiatedSemantics.slprop)
;   (post: (_: a -> PulseCore.InstantiatedSemantics.slprop))
;   (e: PulseCore.Atomic.stt_atomic a opens1 pre post)
;   (_: Prims.squash (PulseCore.Action.inames_subset opens1 opens2)).
;   (* - Could not prove post-condition *)
;   FStar.GhostSet.equal (FStar.GhostSet.union opens1 opens2) opens2 /\
;   (forall (pure_result: Prims.unit).
;       FStar.GhostSet.equal (FStar.GhostSet.union opens1 opens2) opens2 ==>
;       FStar.GhostSet.union opens1 opens2 == opens2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sub_invs_stt_atomic’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.Observability.observability)
       (HasType @x2 PulseCore.Action.inames)
       (HasType @x3 PulseCore.Action.inames)
       (HasType @x4 PulseCore.InstantiatedSemantics.slprop)
       (HasType @x5 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 a))
       (HasType @x6 (PulseCore.Atomic.stt_atomic a @x0 @x1 @x2 @x4 @x5))
       (HasType @x7 (Prims.squash (PulseCore.Action.inames_subset @x2 @x3))))
      ;; def=Prims.fst(409,29-409,97); use=PulseCore.Atomic.fst(156,2-156,8)
      (and
       ;; def=PulseCore.Atomic.fst(156,9-156,53); use=PulseCore.Atomic.fst(156,2-156,8)
       (or
        label_1
        ;; def=PulseCore.Atomic.fst(156,9-156,53); use=PulseCore.Atomic.fst(156,2-156,8)
        (Valid
         ;; def=PulseCore.Atomic.fst(156,9-156,53); use=PulseCore.Atomic.fst(156,2-156,8)
         (FStar.GhostSet.equal
          U_zero
          PulseCore.IndirectionTheorySep.iref
          (FStar.GhostSet.union U_zero PulseCore.IndirectionTheorySep.iref @x2 @x3)
          @x3)))
       ;; def=Prims.fst(409,36-409,97); use=PulseCore.Atomic.fst(156,2-156,8)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=PulseCore.Atomic.fst(156,9-156,53); use=PulseCore.Atomic.fst(156,2-156,8)
           (Valid
            ;; def=PulseCore.Atomic.fst(156,9-156,53); use=PulseCore.Atomic.fst(156,2-156,8)
            (FStar.GhostSet.equal
             U_zero
             PulseCore.IndirectionTheorySep.iref
             (FStar.GhostSet.union U_zero PulseCore.IndirectionTheorySep.iref @x2 @x3)
             @x3)))
          ;; def=PulseCore.Atomic.fst(150,14-150,20); use=PulseCore.Atomic.fst(157,2-157,47)
          (or
           label_2
           ;; def=PulseCore.Atomic.fst(150,14-150,20); use=PulseCore.Atomic.fst(157,2-157,47)
           (= (FStar.GhostSet.union U_zero PulseCore.IndirectionTheorySep.iref @x2 @x3) @x3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Atomic.sub_invs_stt_atomic, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun PulseCore.Atomic.as_ghost_post (Universe Term Term) Term)
(declare-fun PulseCore.Atomic.as_ghost_post@tok (Universe) Term)
(declare-fun PulseCore.Atomic.non_informative_witness (Universe Term) Term)
(declare-fun PulseCore.Atomic.stt_ghost (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_353fa24ea36fc74e34e609010bc3f4e2 (Universe Term Term) Term)
; x: FStar.Ghost.erased a -> y: a{y == x}
(declare-fun Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee (Universe Term) Term)
; post: (_: t -> I.slprop) -> _: erased t -> I.slprop
(declare-fun Tm_arrow_5d833b2092b2ea612614398c56297521 (Universe) Term)
; x: FStar.Ghost.erased a -> PulseCore.InstantiatedSemantics.slprop
(declare-fun Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b (Universe Term) Term)
(declare-fun Tm_refine_c44afbc8478fb2022900a843438c93f5 (Universe Term Term) Term)
; interpretation_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee
;;; Fact-ids: Name Pulse.Lib.NonInformative.revealer; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(6,4-6,52); use=Pulse.Lib.NonInformative.fsti(6,4-6,52)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee @u1 @x2))
     (and
      ;; def=Pulse.Lib.NonInformative.fsti(6,4-6,52); use=Pulse.Lib.NonInformative.fsti(6,4-6,52)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Ghost.erased @u1 @x2))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_c44afbc8478fb2022900a843438c93f5 @u1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.NonInformative_interpretation_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee @u1 @x2)))
    :qid Pulse.Lib.NonInformative_interpretation_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee))
  :named Pulse.Lib.NonInformative_interpretation_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee))
; interpretation_Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b
;;; Fact-ids: Name PulseCore.Action.elim_exists; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(58,15-296,16); use=PulseCore.Action.fsti(296,2-296,5)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b @u1 @x2))
     (and
      ;; def=PulseCore.Action.fsti(58,15-296,16); use=PulseCore.Action.fsti(296,2-296,5)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Ghost.erased @u1 @x2))
         (HasType (ApplyTT @x0 @x3) PulseCore.InstantiatedSemantics.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.Action_interpretation_Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b @u1 @x2)))
    :qid PulseCore.Action_interpretation_Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b))
  :named PulseCore.Action_interpretation_Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b))
; interpretation_Tm_arrow_5d833b2092b2ea612614398c56297521
;;; Fact-ids: Name PulseCore.Atomic.as_ghost_post; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fsti(117,19-117,59); use=PulseCore.Atomic.fsti(117,19-117,59)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5d833b2092b2ea612614398c56297521 @u1))
     (and
      ;; def=PulseCore.Atomic.fsti(117,19-117,59); use=PulseCore.Atomic.fsti(117,19-117,59)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x2 @u1)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Atomic_interpretation_Tm_arrow_5d833b2092b2ea612614398c56297521.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Atomic.fsti(117,19-117,59); use=PulseCore.Atomic.fsti(117,19-117,59)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Atomic_interpretation_Tm_arrow_5d833b2092b2ea612614398c56297521.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5d833b2092b2ea612614398c56297521 @u1)))
    :qid PulseCore.Atomic_interpretation_Tm_arrow_5d833b2092b2ea612614398c56297521))
  :named PulseCore.Atomic_interpretation_Tm_arrow_5d833b2092b2ea612614398c56297521))
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Equation for PulseCore.Atomic.as_ghost_post
;;; Fact-ids: Name PulseCore.Atomic.as_ghost_post; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fsti(117,4-117,17); use=PulseCore.Atomic.fsti(117,4-117,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Atomic.as_ghost_post @u0 @x1 @x2)
     (Tm_abs_353fa24ea36fc74e34e609010bc3f4e2 @u0 @x1 @x2))
    :pattern ((PulseCore.Atomic.as_ghost_post @u0 @x1 @x2))
    :qid equation_PulseCore.Atomic.as_ghost_post))
  :named equation_PulseCore.Atomic.as_ghost_post))
; Equation for PulseCore.Atomic.non_informative_witness
;;; Fact-ids: Name PulseCore.Atomic.non_informative_witness; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fsti(134,5-134,28); use=PulseCore.Atomic.fsti(134,5-134,28)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Atomic.non_informative_witness @u0 @x1)
     (Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee @u0 @x1))
    :pattern ((PulseCore.Atomic.non_informative_witness @u0 @x1))
    :qid equation_PulseCore.Atomic.non_informative_witness))
  :named equation_PulseCore.Atomic.non_informative_witness))
; Equation for PulseCore.Atomic.stt_ghost
;;; Fact-ids: Name PulseCore.Atomic.stt_ghost; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(159,4-159,13); use=PulseCore.Atomic.fst(159,4-159,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Atomic.stt_ghost @u0 @x1 @x2 @x3 @x4)
     (FStar.Ghost.erased
      (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)
      (PulseCore.Action.act
       @u0
       (FStar.Ghost.erased @u0 @x1)
       PulseCore.Action.Ghost@tok
       @x2
       @x3
       (PulseCore.Atomic.as_ghost_post @u0 @x1 @x4))))
    :pattern ((PulseCore.Atomic.stt_ghost @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.Atomic.stt_ghost))
  :named equation_PulseCore.Atomic.stt_ghost))
; function token typing
;;; Fact-ids: Name PulseCore.Atomic.as_ghost_post; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fsti(117,4-117,17); use=PulseCore.Atomic.fsti(117,4-117,17)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.Atomic.as_ghost_post@tok @u0)
     (Tm_arrow_5d833b2092b2ea612614398c56297521 @u0))
    :pattern ((PulseCore.Atomic.as_ghost_post@tok @u0))
    :qid function_token_typing_PulseCore.Atomic.as_ghost_post))
  :named function_token_typing_PulseCore.Atomic.as_ghost_post))
; interpretation_Tm_abs_353fa24ea36fc74e34e609010bc3f4e2
;;; Fact-ids: Name PulseCore.Action.elim_exists; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(296,61-296,64); use=PulseCore.Action.fsti(296,61-296,64)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_353fa24ea36fc74e34e609010bc3f4e2 @u1 @x2 @x3) @x0)
     (ApplyTT @x3 (FStar.Ghost.reveal @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_353fa24ea36fc74e34e609010bc3f4e2 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_353fa24ea36fc74e34e609010bc3f4e2))
  :named interpretation_Tm_abs_353fa24ea36fc74e34e609010bc3f4e2))
; kinding_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee
;;; Fact-ids: Name Pulse.Lib.NonInformative.revealer; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(6,4-6,52); use=Pulse.Lib.NonInformative.fsti(6,4-6,52)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee))
  :named kinding_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee))
; kinding_Tm_arrow_5d833b2092b2ea612614398c56297521
;;; Fact-ids: Name PulseCore.Atomic.as_ghost_post; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fsti(117,19-117,59); use=PulseCore.Atomic.fsti(117,19-117,59)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_arrow_5d833b2092b2ea612614398c56297521 @u0)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_5d833b2092b2ea612614398c56297521 @u0)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u0)))))
    :qid kinding_Tm_arrow_5d833b2092b2ea612614398c56297521))
  :named kinding_Tm_arrow_5d833b2092b2ea612614398c56297521))
; kinding_Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b
;;; Fact-ids: Name PulseCore.Action.elim_exists; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(58,15-296,16); use=PulseCore.Action.fsti(296,2-296,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b @u0 @x1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b @u0 @x1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0))))
    :qid kinding_Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b))
  :named kinding_Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b))
; Lemma: FStar.Ghost.hide_reveal
;;; Fact-ids: Name FStar.Ghost.hide_reveal; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     ;; def=FStar.Ghost.fsti(58,21-58,43); use=FStar.Ghost.fsti(58,21-58,43)
     (= (FStar.Ghost.hide @u0 @x1 (FStar.Ghost.reveal @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.hide_reveal))
  :named lemma_FStar.Ghost.hide_reveal))
; Lemma: FStar.Ghost.reveal_hide
;;; Fact-ids: Name FStar.Ghost.reveal_hide; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     ;; def=FStar.Ghost.fsti(60,51-60,73); use=FStar.Ghost.fsti(60,51-60,73)
     (= (FStar.Ghost.reveal @u0 @x1 (FStar.Ghost.hide @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.reveal_hide))
  :named lemma_FStar.Ghost.reveal_hide))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.NonInformative.revealer; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(6,26-6,52); use=Pulse.Lib.NonInformative.fsti(6,26-6,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c44afbc8478fb2022900a843438c93f5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fsti(6,31-6,50)
      (= @x1 (FStar.Ghost.reveal @u2 @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c44afbc8478fb2022900a843438c93f5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c44afbc8478fb2022900a843438c93f5))
  :named refinement_interpretation_Tm_refine_c44afbc8478fb2022900a843438c93f5))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.NonInformative.revealer; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(6,26-6,52); use=Pulse.Lib.NonInformative.fsti(6,26-6,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c44afbc8478fb2022900a843438c93f5 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c44afbc8478fb2022900a843438c93f5 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c44afbc8478fb2022900a843438c93f5))
  :named refinement_kinding_Tm_refine_c44afbc8478fb2022900a843438c93f5))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Atomic.as_ghost_post; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fsti(117,4-117,17); use=PulseCore.Atomic.fsti(117,4-117,17)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Atomic.fsti(117,4-117,17); use=PulseCore.Atomic.fsti(117,4-117,17)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.Atomic.as_ghost_post@tok @u0) @x1) @x2)
       (PulseCore.Atomic.as_ghost_post @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.Atomic.as_ghost_post@tok @u0) @x1) @x2))
      :pattern ((PulseCore.Atomic.as_ghost_post @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.Atomic.as_ghost_post.1))
    :pattern ((PulseCore.Atomic.as_ghost_post@tok @u0))
    :qid token_correspondence_PulseCore.Atomic.as_ghost_post))
  :named token_correspondence_PulseCore.Atomic.as_ghost_post))
; free var typing
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Ghost.erased @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid typing_FStar.Ghost.erased))
  :named typing_FStar.Ghost.erased))
; free var typing
;;; Fact-ids: Name FStar.Ghost.hide; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(55,4-55,8); use=FStar.Ghost.fsti(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Ghost.hide @u0 @x1 @x2) (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid typing_FStar.Ghost.hide))
  :named typing_FStar.Ghost.hide))
; free var typing
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(53,4-53,10); use=FStar.Ghost.fsti(53,4-53,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     (HasType (FStar.Ghost.reveal @u0 @x1 @x2) @x1))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid typing_FStar.Ghost.reveal))
  :named typing_FStar.Ghost.reveal))
; free var typing
;;; Fact-ids: Name PulseCore.Atomic.as_ghost_post; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fsti(117,4-117,17); use=PulseCore.Atomic.fsti(117,4-117,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0)))
     (HasType
      (PulseCore.Atomic.as_ghost_post @u0 @x1 @x2)
      (Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b @u0 @x1)))
    :pattern ((PulseCore.Atomic.as_ghost_post @u0 @x1 @x2))
    :qid typing_PulseCore.Atomic.as_ghost_post))
  :named typing_PulseCore.Atomic.as_ghost_post))
; free var typing
;;; Fact-ids: Name PulseCore.Atomic.non_informative_witness; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fsti(134,5-134,28); use=PulseCore.Atomic.fsti(134,5-134,28)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (PulseCore.Atomic.non_informative_witness @u0 @x1) (Tm_type @u0)))
    :pattern ((PulseCore.Atomic.non_informative_witness @u0 @x1))
    :qid typing_PulseCore.Atomic.non_informative_witness))
  :named typing_PulseCore.Atomic.non_informative_witness))
; free var typing
;;; Fact-ids: Name PulseCore.Atomic.stt_ghost; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(159,4-159,13); use=PulseCore.Atomic.fst(159,4-159,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 PulseCore.Action.inames)
      (HasType @x3 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x4 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0)))
     (HasType
      (PulseCore.Atomic.stt_ghost @u0 @x1 @x2 @x3 @x4)
      (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :pattern ((PulseCore.Atomic.stt_ghost @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Atomic.stt_ghost))
  :named typing_PulseCore.Atomic.stt_ghost))
; typing_Tm_abs_353fa24ea36fc74e34e609010bc3f4e2
;;; Fact-ids: Name PulseCore.Action.elim_exists; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(296,61-296,64); use=PulseCore.Action.fsti(296,61-296,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_353fa24ea36fc74e34e609010bc3f4e2 @u0 @x1 @x2)
     (Tm_arrow_7c18f9b7a6fbefc867e0cf2e2b28d03b @u0 @x1))
    :pattern ((Tm_abs_353fa24ea36fc74e34e609010bc3f4e2 @u0 @x1 @x2))
    :qid typing_Tm_abs_353fa24ea36fc74e34e609010bc3f4e2))
  :named typing_Tm_abs_353fa24ea36fc74e34e609010bc3f4e2))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Atomic.as_ghost_post @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Atomic.as_ghost_post@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Atomic.as_ghost_post @u0 @x1 @x2))
    :qid @kick_partial_app_041d6cb4f084b3c8debac24f0d6f6142))
  :named @kick_partial_app_041d6cb4f084b3c8debac24f0d6f6142))
; Encoding query formula : forall (a: Type)
;   (opens: PulseCore.Action.inames)
;   (pre: PulseCore.InstantiatedSemantics.slprop)
;   (post: (_: a -> PulseCore.InstantiatedSemantics.slprop))
;   (e: PulseCore.Atomic.stt_ghost a opens pre post)
;   (reveal_a: PulseCore.Atomic.non_informative_witness a).
;   (* - Could not prove post-condition *)
;   forall (x: FStar.Ghost.erased a).
;     (* - Could not prove post-condition *)
;     post (reveal_a x) == PulseCore.Atomic.as_ghost_post post x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lift_ghost_neutral’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.Action.inames)
       (HasType @x2 PulseCore.InstantiatedSemantics.slprop)
       (HasType @x3 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 a))
       (HasType @x4 (PulseCore.Atomic.stt_ghost a @x0 @x1 @x2 @x3))
       (HasType @x5 (PulseCore.Atomic.non_informative_witness a @x0)))
      ;; def=PulseCore.Atomic.fst(179,2-179,84); use=PulseCore.Atomic.fst(179,2-179,84)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (FStar.Ghost.erased a @x0))
         ;; def=PulseCore.Action.fsti(67,16-75,43); use=PulseCore.Atomic.fst(179,49-179,83)
         (or
          label_1
          ;; def=PulseCore.Action.fsti(67,16-75,43); use=PulseCore.Atomic.fst(179,49-179,83)
          (=
           (ApplyTT @x3 (ApplyTT @x5 @x6))
           (ApplyTT (ApplyTT (ApplyTT (PulseCore.Atomic.as_ghost_post@tok a) @x0) @x3) @x6))))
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

; QUERY ID: (PulseCore.Atomic.lift_ghost_neutral, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Atomic.as_ghost_post @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Atomic.as_ghost_post@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Atomic.as_ghost_post @u0 @x1 @x2))
    :qid @kick_partial_app_041d6cb4f084b3c8debac24f0d6f6142))
  :named @kick_partial_app_041d6cb4f084b3c8debac24f0d6f6142))

; Encoding query formula : forall (a: Type)
;   (opens: PulseCore.Action.inames)
;   (pre1: PulseCore.InstantiatedSemantics.slprop)
;   (pre2: PulseCore.InstantiatedSemantics.slprop)
;   (_: (_: a -> PulseCore.InstantiatedSemantics.slprop))
;   (post2: (_: a -> PulseCore.InstantiatedSemantics.slprop))
;   (pf1: Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv pre1 pre2))
;   (pf2: Prims.squash (PulseCore.InstantiatedSemantics.slprop_post_equiv _ post2))
;   (e: PulseCore.Atomic.stt_ghost a opens pre1 _).
;   (* - Could not prove post-condition *)
;   PulseCore.InstantiatedSemantics.slprop_equiv pre1 pre2 /\
;   (forall (any_result: PulseCore.InstantiatedSemantics.slprop).
;       pre2 == any_result ==>
;       (forall (x: FStar.Ghost.erased a).
;           PulseCore.InstantiatedSemantics.slprop_equiv (PulseCore.Atomic.as_ghost_post _ x)
;             (PulseCore.Atomic.as_ghost_post post2 x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sub_ghost’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.Action.inames)
       (HasType @x2 PulseCore.InstantiatedSemantics.slprop)
       (HasType @x3 PulseCore.InstantiatedSemantics.slprop)
       (HasType @x4 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 a))
       (HasType @x5 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 a))
       (HasType @x6 (Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv @x2 @x3)))
       (HasType @x7 (Prims.squash (PulseCore.InstantiatedSemantics.slprop_post_equiv a @x0 @x4 @x5)))
       (HasType @x8 (PulseCore.Atomic.stt_ghost a @x0 @x1 @x2 @x4)))
      ;; def=Prims.fst(427,77-427,89); use=PulseCore.Atomic.fst(216,2-216,49)
      (and
       ;; def=PulseCore.Action.fsti(120,19-120,40); use=PulseCore.Atomic.fst(216,20-216,24)
       (or
        label_1
        ;; def=PulseCore.Action.fsti(120,19-120,40); use=PulseCore.Atomic.fst(216,20-216,24)
        (Valid
         ;; def=PulseCore.Action.fsti(120,19-120,40); use=PulseCore.Atomic.fst(216,20-216,24)
         (PulseCore.InstantiatedSemantics.slprop_equiv @x2 @x3)))
       ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(216,2-216,49)
       (forall ((@x9 Term))
        (! (implies
          (and
           (HasType @x9 PulseCore.InstantiatedSemantics.slprop)
           ;; def=PulseCore.Action.fsti(120,5-120,9); use=PulseCore.Atomic.fst(216,2-216,49)
           (= @x3 @x9))
          ;; def=PulseCore.Action.fsti(121,25-121,66); use=PulseCore.Atomic.fst(216,25-216,46)
          (forall ((@x10 Term))
           (! (implies
             (HasType @x10 (FStar.Ghost.erased a @x0))
             ;; def=PulseCore.Action.fsti(121,35-121,66); use=PulseCore.Atomic.fst(216,25-216,46)
             (or
              label_2
              ;; def=PulseCore.Action.fsti(121,35-121,66); use=PulseCore.Atomic.fst(216,25-216,46)
              (Valid
               ;; def=PulseCore.Action.fsti(121,35-121,66); use=PulseCore.Atomic.fst(216,25-216,46)
               (PulseCore.InstantiatedSemantics.slprop_equiv
                (ApplyTT (ApplyTT (ApplyTT (PulseCore.Atomic.as_ghost_post@tok a) @x0) @x4) @x10)
                (ApplyTT (ApplyTT (ApplyTT (PulseCore.Atomic.as_ghost_post@tok a) @x0) @x5) @x10)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Atomic.sub_ghost, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun PulseCore.Action.op_Hat_Hat (Term Term) Term)
(declare-fun PulseCore.Action.weaken (Universe Term Term Term Term Term Term Term Term) Term)
; Equation for PulseCore.Action.op_Hat_Hat
;;; Fact-ids: Name PulseCore.Action.op_Hat_Hat; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(31,6-31,8); use=PulseCore.Action.fsti(31,6-31,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.Action.op_Hat_Hat @x0 @x1)
     (let ((@lb2 (Prims.op_Equality PulseCore.Action.reifiability @x0 @x1)))
      (ite (= @lb2 (BoxBool true)) @x0 PulseCore.Action.Atomic@tok)))
    :pattern ((PulseCore.Action.op_Hat_Hat @x0 @x1))
    :qid equation_PulseCore.Action.op_Hat_Hat))
  :named equation_PulseCore.Action.op_Hat_Hat))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
; free var typing
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     (HasType (Prims.op_Equality @x0 @x1 @x2) Prims.bool))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid typing_Prims.op_Equality))
  :named typing_Prims.op_Equality))
; free var typing
;;; Fact-ids: Name PulseCore.Action.op_Hat_Hat; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(31,6-31,8); use=PulseCore.Action.fsti(31,6-31,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 PulseCore.Action.reifiability) (HasType @x1 PulseCore.Action.reifiability))
     (HasType (PulseCore.Action.op_Hat_Hat @x0 @x1) PulseCore.Action.reifiability))
    :pattern ((PulseCore.Action.op_Hat_Hat @x0 @x1))
    :qid typing_PulseCore.Action.op_Hat_Hat))
  :named typing_PulseCore.Action.op_Hat_Hat))
; free var typing
;;; Fact-ids: Name PulseCore.Action.weaken; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(105,4-105,10); use=PulseCore.Action.fsti(105,4-105,10)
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
      (HasType @x2 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x3 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0))
      (HasType @x4 PulseCore.Action.reifiability)
      (HasType @x5 PulseCore.Action.reifiability)
      (HasType @x6 PulseCore.Action.inames)
      (HasType @x7 PulseCore.Action.inames)
      (HasType @x8 (PulseCore.Action.act @u0 @x1 @x4 @x6 @x2 @x3)))
     (HasType
      (PulseCore.Action.weaken @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (PulseCore.Action.act
       @u0
       @x1
       (PulseCore.Action.op_Hat_Hat @x4 @x5)
       (FStar.GhostSet.union U_zero PulseCore.IndirectionTheorySep.iref @x6 @x7)
       @x2
       @x3)))
    :pattern ((PulseCore.Action.weaken @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_PulseCore.Action.weaken))
  :named typing_PulseCore.Action.weaken))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (opens1: PulseCore.Action.inames)
;   (opens2: PulseCore.Action.inames)
;   (pre: PulseCore.InstantiatedSemantics.slprop)
;   (post: (_: a -> PulseCore.InstantiatedSemantics.slprop))
;   (e: PulseCore.Atomic.stt_ghost a opens1 pre post)
;   (_: Prims.squash (PulseCore.Action.inames_subset opens1 opens2)).
;   (* - Could not prove post-condition *)
;   FStar.GhostSet.equal (FStar.GhostSet.union opens1 opens2) opens2 /\
;   (forall (pure_result: Prims.unit).
;       FStar.GhostSet.equal (FStar.GhostSet.union opens1 opens2) opens2 ==>
;       (forall (return_val: Type).
;           return_val ==
;           PulseCore.Action.act (FStar.Ghost.erased a)
;             PulseCore.Action.Ghost
;             opens2
;             pre
;             (PulseCore.Atomic.as_ghost_post post) ==>
;           (forall (return_val: Type).
;               return_val ==
;               PulseCore.Action.act (FStar.Ghost.erased a)
;                 PulseCore.Action.Ghost
;                 opens1
;                 pre
;                 (PulseCore.Atomic.as_ghost_post post) ==>
;               (forall (any_result: PulseCore.Atomic.stt_ghost a opens1 pre post).
;                   e == any_result ==>
;                   (forall (any_result:
;                       PulseCore.Action.act (FStar.Ghost.erased a)
;                         PulseCore.Action.Ghost
;                         opens1
;                         pre
;                         (PulseCore.Atomic.as_ghost_post post)).
;                       e == any_result ==>
;                       (forall (any_result:
;                           PulseCore.Action.act (FStar.Ghost.erased a)
;                             (PulseCore.Action.Ghost ^^ PulseCore.Action.Ghost)
;                             (FStar.GhostSet.union opens1 opens2)
;                             pre
;                             (PulseCore.Atomic.as_ghost_post post)).
;                           PulseCore.Action.weaken opens2 e == any_result ==>
;                           FStar.GhostSet.union opens1 opens2 == opens2))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sub_invs_stt_ghost’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.Action.inames)
       (HasType @x2 PulseCore.Action.inames)
       (HasType @x3 PulseCore.InstantiatedSemantics.slprop)
       (HasType @x4 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 a))
       (HasType @x5 (PulseCore.Atomic.stt_ghost a @x0 @x1 @x3 @x4))
       (HasType @x6 (Prims.squash (PulseCore.Action.inames_subset @x1 @x2))))
      ;; def=Prims.fst(409,29-409,97); use=PulseCore.Atomic.fst(226,2-226,8)
      (and
       ;; def=PulseCore.Atomic.fst(226,9-226,53); use=PulseCore.Atomic.fst(226,2-226,8)
       (or
        label_1
        ;; def=PulseCore.Atomic.fst(226,9-226,53); use=PulseCore.Atomic.fst(226,2-226,8)
        (Valid
         ;; def=PulseCore.Atomic.fst(226,9-226,53); use=PulseCore.Atomic.fst(226,2-226,8)
         (FStar.GhostSet.equal
          U_zero
          PulseCore.IndirectionTheorySep.iref
          (FStar.GhostSet.union U_zero PulseCore.IndirectionTheorySep.iref @x1 @x2)
          @x2)))
       ;; def=Prims.fst(409,36-409,97); use=PulseCore.Atomic.fst(226,2-226,8)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=PulseCore.Atomic.fst(226,9-226,53); use=PulseCore.Atomic.fst(226,2-226,8)
           (Valid
            ;; def=PulseCore.Atomic.fst(226,9-226,53); use=PulseCore.Atomic.fst(226,2-226,8)
            (FStar.GhostSet.equal
             U_zero
             PulseCore.IndirectionTheorySep.iref
             (FStar.GhostSet.union U_zero PulseCore.IndirectionTheorySep.iref @x1 @x2)
             @x2)))
          ;; def=Prims.fst(322,2-322,58); use=PulseCore.Atomic.fst(226,2-227,51)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) a)))
              ;; def=Prims.fst(322,26-322,41); use=PulseCore.Atomic.fst(226,2-227,51)
              (=
               @x8
               (PulseCore.Action.act
                a
                (FStar.Ghost.erased a @x0)
                PulseCore.Action.Ghost@tok
                @x2
                @x3
                (PulseCore.Atomic.as_ghost_post a @x0 @x4))))
             ;; def=Prims.fst(322,2-322,58); use=PulseCore.Atomic.fst(226,2-227,51)
             (forall ((@x9 Term))
              (! (implies
                (and
                 (HasType
                  @x9
                  (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) a)))
                 ;; def=Prims.fst(322,26-322,41); use=PulseCore.Atomic.fst(226,2-227,51)
                 (=
                  @x9
                  (PulseCore.Action.act
                   a
                   (FStar.Ghost.erased a @x0)
                   PulseCore.Action.Ghost@tok
                   @x1
                   @x3
                   (PulseCore.Atomic.as_ghost_post a @x0 @x4))))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(226,2-227,51)
                (forall ((@x10 Term))
                 (! (implies
                   (and
                    (HasType @x10 (PulseCore.Atomic.stt_ghost a @x0 @x1 @x3 @x4))
                    ;; def=PulseCore.Atomic.fst(226,2-227,51); use=PulseCore.Atomic.fst(226,2-227,51)
                    (= @x5 @x10))
                   ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(226,2-227,51)
                   (forall ((@x11 Term))
                    (! (implies
                      (and
                       (HasType
                        @x11
                        (PulseCore.Action.act
                         a
                         (FStar.Ghost.erased a @x0)
                         PulseCore.Action.Ghost@tok
                         @x1
                         @x3
                         (PulseCore.Atomic.as_ghost_post a @x0 @x4)))
                       ;; def=PulseCore.Action.fsti(111,5-111,6); use=PulseCore.Atomic.fst(226,2-227,51)
                       (=
                        (FStar.Ghost.reveal
                         (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) a)
                         (PulseCore.Action.act
                          a
                          (FStar.Ghost.erased a @x0)
                          PulseCore.Action.Ghost@tok
                          @x1
                          @x3
                          (PulseCore.Atomic.as_ghost_post a @x0 @x4))
                         @x5)
                        @x11))
                      ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(226,2-227,51)
                      (forall ((@x12 Term))
                       (! (implies
                         (and
                          (HasType
                           @x12
                           (PulseCore.Action.act
                            a
                            (FStar.Ghost.erased a @x0)
                            (PulseCore.Action.op_Hat_Hat
                             PulseCore.Action.Ghost@tok
                             PulseCore.Action.Ghost@tok)
                            (FStar.GhostSet.union U_zero PulseCore.IndirectionTheorySep.iref @x1 @x2)
                            @x3
                            (PulseCore.Atomic.as_ghost_post a @x0 @x4)))
                          ;; def=PulseCore.Atomic.fst(160,15-227,51); use=PulseCore.Atomic.fst(226,2-227,51)
                          (=
                           (PulseCore.Action.weaken
                            a
                            (FStar.Ghost.erased a @x0)
                            @x3
                            (PulseCore.Atomic.as_ghost_post a @x0 @x4)
                            PulseCore.Action.Ghost@tok
                            PulseCore.Action.Ghost@tok
                            @x1
                            @x2
                            (FStar.Ghost.reveal
                             (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) a)
                             (PulseCore.Action.act
                              a
                              (FStar.Ghost.erased a @x0)
                              PulseCore.Action.Ghost@tok
                              @x1
                              @x3
                              (PulseCore.Atomic.as_ghost_post a @x0 @x4))
                             @x5))
                           @x12))
                         ;; def=PulseCore.Atomic.fst(220,14-220,20); use=PulseCore.Atomic.fst(227,13-227,51)
                         (or
                          label_2
                          ;; def=PulseCore.Atomic.fst(220,14-220,20); use=PulseCore.Atomic.fst(227,13-227,51)
                          (=
                           (FStar.GhostSet.union U_zero PulseCore.IndirectionTheorySep.iref @x1 @x2)
                           @x2)))
                        :qid @query.6)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Atomic.sub_invs_stt_ghost, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Action.return (Universe Term Term Term Term Term) Term)
(declare-fun PulseCore.Atomic.lift_neutral_ghost (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_211be5a5d1b84b8991ec803e72870f07 (Term Universe Term Term) Term)
; x: a -> A.act (erased a) A.Ghost opens (post x) (as_ghost_post post)
(declare-fun Tm_arrow_89b9124283ce8469d4db9c112b87bf9f (Term Universe Term Term) Term)
; interpretation_Tm_arrow_89b9124283ce8469d4db9c112b87bf9f
;;; Fact-ids: Name PulseCore.Atomic.lift_neutral_ghost; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(182,6-182,7); use=PulseCore.Atomic.fst(186,18-188,14)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_89b9124283ce8469d4db9c112b87bf9f @x1 @u2 @x3 @x4))
     (and
      ;; def=PulseCore.Atomic.fst(182,6-182,7); use=PulseCore.Atomic.fst(186,18-188,14)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType
          (ApplyTT @x0 @x5)
          (PulseCore.Action.act
           @u2
           (FStar.Ghost.erased @u2 @x1)
           PulseCore.Action.Ghost@tok
           @x3
           (ApplyTT @x4 @x5)
           (PulseCore.Atomic.as_ghost_post @u2 @x1 @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.Atomic_interpretation_Tm_arrow_89b9124283ce8469d4db9c112b87bf9f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_89b9124283ce8469d4db9c112b87bf9f @x1 @u2 @x3 @x4)))
    :qid PulseCore.Atomic_interpretation_Tm_arrow_89b9124283ce8469d4db9c112b87bf9f))
  :named PulseCore.Atomic_interpretation_Tm_arrow_89b9124283ce8469d4db9c112b87bf9f))
; Equation for PulseCore.Atomic.lift_neutral_ghost
;;; Fact-ids: Name PulseCore.Atomic.lift_neutral_ghost; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(181,4-181,22); use=PulseCore.Atomic.fst(181,4-181,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.Atomic.lift_neutral_ghost @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.Ghost.hide
      (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)
      (PulseCore.Action.act
       @u0
       (FStar.Ghost.erased @u0 @x1)
       PulseCore.Action.Ghost@tok
       @x2
       @x3
       (PulseCore.Atomic.as_ghost_post @u0 @x1 @x4))
      (PulseCore.Action.bind_ghost
       @u0
       @u0
       @x1
       (FStar.Ghost.erased @u0 @x1)
       @x2
       @x3
       @x4
       (PulseCore.Atomic.as_ghost_post @u0 @x1 @x4)
       @x5
       (Tm_abs_211be5a5d1b84b8991ec803e72870f07 @x1 @u0 @x2 @x4))))
    :pattern ((PulseCore.Atomic.lift_neutral_ghost @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.Atomic.lift_neutral_ghost))
  :named equation_PulseCore.Atomic.lift_neutral_ghost))
; interpretation_Tm_abs_211be5a5d1b84b8991ec803e72870f07
;;; Fact-ids: Name PulseCore.Atomic.lift_neutral_ghost; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(188,26-188,74); use=PulseCore.Atomic.fst(188,26-188,74)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_211be5a5d1b84b8991ec803e72870f07 @x1 @u2 @x3 @x4) @x0)
     (PulseCore.Action.return
      @u2
      (FStar.Ghost.erased @u2 @x1)
      PulseCore.Action.Ghost@tok
      @x3
      (PulseCore.Atomic.as_ghost_post @u2 @x1 @x4)
      (FStar.Ghost.hide @u2 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_211be5a5d1b84b8991ec803e72870f07 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_211be5a5d1b84b8991ec803e72870f07))
  :named interpretation_Tm_abs_211be5a5d1b84b8991ec803e72870f07))
; kinding_Tm_arrow_89b9124283ce8469d4db9c112b87bf9f
;;; Fact-ids: Name PulseCore.Atomic.lift_neutral_ghost; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(182,6-182,7); use=PulseCore.Atomic.fst(186,18-188,14)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_89b9124283ce8469d4db9c112b87bf9f @x0 @u1 @x2 @x3)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_89b9124283ce8469d4db9c112b87bf9f @x0 @u1 @x2 @x3)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u1))))
    :qid kinding_Tm_arrow_89b9124283ce8469d4db9c112b87bf9f))
  :named kinding_Tm_arrow_89b9124283ce8469d4db9c112b87bf9f))
; free var typing
;;; Fact-ids: Name PulseCore.Action.return; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(61,4-61,10); use=PulseCore.Action.fsti(61,4-61,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 PulseCore.Action.reifiability)
      (HasType @x3 PulseCore.Action.inames)
      (HasType @x4 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0))
      (HasType @x5 @x1))
     (HasType
      (PulseCore.Action.return @u0 @x1 @x2 @x3 @x4 @x5)
      (PulseCore.Action.act @u0 @x1 @x2 @x3 (ApplyTT @x4 @x5) @x4)))
    :pattern ((PulseCore.Action.return @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.Action.return))
  :named typing_PulseCore.Action.return))
; free var typing
;;; Fact-ids: Name PulseCore.Atomic.lift_neutral_ghost; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(181,4-181,22); use=PulseCore.Atomic.fst(181,4-181,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 PulseCore.Action.inames)
      (HasType @x3 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x4 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0))
      (HasType
       @x5
       (PulseCore.Atomic.stt_atomic @u0 @x1 PulseCore.Observability.Neutral@tok @x2 @x3 @x4)))
     (HasType
      (PulseCore.Atomic.lift_neutral_ghost @u0 @x1 @x2 @x3 @x4 @x5)
      (PulseCore.Atomic.stt_ghost @u0 @x1 @x2 @x3 @x4)))
    :pattern ((PulseCore.Atomic.lift_neutral_ghost @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.Atomic.lift_neutral_ghost))
  :named typing_PulseCore.Atomic.lift_neutral_ghost))
; typing_Tm_abs_211be5a5d1b84b8991ec803e72870f07
;;; Fact-ids: Name PulseCore.Atomic.lift_neutral_ghost; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(188,26-188,74); use=PulseCore.Atomic.fst(188,26-188,74)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_211be5a5d1b84b8991ec803e72870f07 @x0 @u1 @x2 @x3)
     (Tm_arrow_89b9124283ce8469d4db9c112b87bf9f @x0 @u1 @x2 @x3))
    :pattern ((Tm_abs_211be5a5d1b84b8991ec803e72870f07 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_211be5a5d1b84b8991ec803e72870f07))
  :named typing_Tm_abs_211be5a5d1b84b8991ec803e72870f07))
(push) ;; push{1
; universe local constant
(declare-fun uu___46 () Universe)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_f92a4fc862c520a02abd6740daf9ee9a (Term Universe Term) Term)
; typing_Tm_abs_f92a4fc862c520a02abd6740daf9ee9a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(254,18-254,38); use=PulseCore.Atomic.fst(251,1-258,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_f92a4fc862c520a02abd6740daf9ee9a @x0 @u1 @x2)
     (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 @u1))
    :pattern ((Tm_abs_f92a4fc862c520a02abd6740daf9ee9a @x0 @u1 @x2))
    :qid typing_Tm_abs_f92a4fc862c520a02abd6740daf9ee9a))
  :named typing_Tm_abs_f92a4fc862c520a02abd6740daf9ee9a))
; interpretation_Tm_abs_f92a4fc862c520a02abd6740daf9ee9a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(254,18-254,38); use=PulseCore.Atomic.fst(251,1-258,3)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f92a4fc862c520a02abd6740daf9ee9a @x1 @u2 @x3) @x0)
     (PulseCore.InstantiatedSemantics.pure (Prims.eq2 @u2 @x1 (FStar.Ghost.reveal @u2 @x1 @x3) @x0)))
    :pattern ((ApplyTT (Tm_abs_f92a4fc862c520a02abd6740daf9ee9a @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_f92a4fc862c520a02abd6740daf9ee9a))
  :named interpretation_Tm_abs_f92a4fc862c520a02abd6740daf9ee9a))

(declare-fun Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(42,11-42,26); use=PulseCore.Atomic.fst(251,1-258,3)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.Atomic.fst(42,11-42,26); use=PulseCore.Atomic.fst(251,1-258,3)
      (=
       (PulseCore.InstantiatedSemantics.pure Prims.l_True)
       (PulseCore.InstantiatedSemantics.emp Dummy_value))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3))
    :qid refinement_interpretation_Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3))
  :named refinement_interpretation_Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3))
; haseq for Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_85d0de6261c851c1dfaa7d47c4789cf3))





; Encoding query formula : forall (a: Type) (x: FStar.Ghost.erased a).
;   (* - Could not prove post-condition *)
;   forall (any_result:
;     PulseCore.Atomic.stt_ghost a
;       PulseCore.Action.emp_inames
;       (PulseCore.InstantiatedSemantics.pure Prims.l_True)
;       (fun y -> PulseCore.InstantiatedSemantics.pure (x == y))).
;     PulseCore.Atomic.lift_neutral_ghost (PulseCore.Action.return x) == any_result ==>
;     (forall (b: Prims.squash Prims.l_True)
;         (any_result:
;         Prims.squash (PulseCore.InstantiatedSemantics.pure Prims.l_True ==
;             PulseCore.InstantiatedSemantics.emp))
;         (any_result:
;         Prims.squash (PulseCore.InstantiatedSemantics.pure Prims.l_True ==
;             PulseCore.InstantiatedSemantics.emp)).
;         PulseCore.InstantiatedSemantics.pure Prims.l_True == PulseCore.InstantiatedSemantics.emp)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ghost_reveal’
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
      (and (HasType @x0 (Tm_type uu___46)) (HasType @x1 (FStar.Ghost.erased uu___46 @x0)))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(251,1-258,3)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType
           @x2
           (PulseCore.Atomic.stt_ghost
            uu___46
            @x0
            (PulseCore.Action.emp_inames Dummy_value)
            (PulseCore.InstantiatedSemantics.pure Prims.l_True)
            (Tm_abs_f92a4fc862c520a02abd6740daf9ee9a @x0 uu___46 @x1)))
          ;; def=PulseCore.Atomic.fst(251,6-255,46); use=PulseCore.Atomic.fst(251,6-255,46)
          (=
           (PulseCore.Atomic.lift_neutral_ghost
            uu___46
            @x0
            (PulseCore.Action.emp_inames Dummy_value)
            (PulseCore.InstantiatedSemantics.pure Prims.l_True)
            (Tm_abs_f92a4fc862c520a02abd6740daf9ee9a @x0 uu___46 @x1)
            (PulseCore.Action.return
             uu___46
             @x0
             (PulseCore.Atomic.r_of_obs PulseCore.Observability.Neutral@tok)
             (PulseCore.Action.emp_inames Dummy_value)
             (Tm_abs_f92a4fc862c520a02abd6740daf9ee9a @x0 uu___46 @x1)
             (FStar.Ghost.reveal uu___46 @x0 @x1)))
           @x2))
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.Atomic.fst(251,1-258,3)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
            ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(251,1-258,3)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3)
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(251,1-258,3)
               (forall ((@x5 Term))
                (! (implies
                  (HasType @x5 Tm_refine_85d0de6261c851c1dfaa7d47c4789cf3)
                  ;; def=PulseCore.Atomic.fst(250,25-253,37); use=PulseCore.Atomic.fst(258,2-258,3)
                  (or
                   label_1
                   ;; def=PulseCore.Atomic.fst(250,25-253,37); use=PulseCore.Atomic.fst(258,2-258,3)
                   (=
                    (PulseCore.InstantiatedSemantics.pure Prims.l_True)
                    (PulseCore.InstantiatedSemantics.emp Dummy_value))))
                 :qid @query.4)))
              :qid @query.3)))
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

; QUERY ID: (PulseCore.Atomic.ghost_reveal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___188 () Universe)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(279,69-279,81)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
  :named refinement_kinding_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(279,69-279,81)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(279,69-279,81)
      (= (ApplyTT @x2 @x3) (ApplyTT @x4 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
  :named refinement_interpretation_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
; haseq for Tm_refine_93485bae8aa169fc1f8442e19db0b2a4
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(279,69-279,81)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2))))
    :qid haseqTm_refine_93485bae8aa169fc1f8442e19db0b2a4))
  :named haseqTm_refine_93485bae8aa169fc1f8442e19db0b2a4))
; x: t -> squash (p x == q x)
(declare-fun Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee (Term Term Term Universe) Term)
; kinding_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(279,29-279,81); use=PulseCore.Atomic.fst(279,57-279,81)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee))
  :named kinding_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(279,29-279,81); use=PulseCore.Atomic.fst(279,57-279,81)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee @x2 @x3 @x4 @u5)))
    :qid PulseCore.Atomic_pre_typing_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee))
  :named PulseCore.Atomic_pre_typing_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee))
; interpretation_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(279,29-279,81); use=PulseCore.Atomic.fst(279,57-279,81)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee @x1 @x2 @x3 @u4))
     (and
      ;; def=PulseCore.Atomic.fst(279,29-279,81); use=PulseCore.Atomic.fst(279,57-279,81)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x2 @x5 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.Atomic_interpretation_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee @x1 @x2 @x3 @u4)))
    :qid PulseCore.Atomic_interpretation_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee))
  :named PulseCore.Atomic_interpretation_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee))


; Encoding query formula : forall (t: Type)
;   (p: (_: t -> PulseCore.InstantiatedSemantics.slprop))
;   (q: (_: t -> PulseCore.InstantiatedSemantics.slprop))
;   (h: (x: t -> Prims.squash (p x == q x))).
;   (* - Could not prove post-condition *)
;   forall (x: t).
;     (* - Could not prove post-condition *)
;     forall (b: Prims.squash (p x == q x))
;       (any_result: Prims.squash (p x == q x))
;       (b: Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv (p x) (p x))).
;       PulseCore.InstantiatedSemantics.slprop_equiv (p x) (p x) ==>
;       PulseCore.InstantiatedSemantics.slprop_equiv (p x) (q x)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slprop_post_equiv_intro’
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
       (HasType @x0 (Tm_type uu___188))
       (HasType @x1 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 uu___188))
       (HasType @x2 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 uu___188))
       (HasType @x3 (Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee @x0 @x1 @x2 uu___188)))
      ;; def=PulseCore.Atomic.fst(280,2-281,34); use=PulseCore.Atomic.fst(280,2-281,34)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x0)
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.Atomic.fst(281,4-281,34)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x1 @x4 @x2))
            ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(281,4-281,34)
            (forall ((@x6 Term))
             (! (implies
               (HasType @x6 (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x1 @x4 @x2))
               ;; def=Prims.fst(381,28-381,49); use=PulseCore.Atomic.fst(281,4-281,34)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType
                    @x7
                    (Prims.squash
                     (PulseCore.InstantiatedSemantics.slprop_equiv
                      (ApplyTT @x1 @x4)
                      (ApplyTT @x1 @x4))))
                   ;; def=PulseCore.InstantiatedSemantics.fsti(54,2-54,18); use=PulseCore.Atomic.fst(281,10-281,27)
                   (Valid
                    ;; def=PulseCore.InstantiatedSemantics.fsti(54,2-54,18); use=PulseCore.Atomic.fst(281,10-281,27)
                    (PulseCore.InstantiatedSemantics.slprop_equiv
                     (ApplyTT @x1 @x4)
                     (ApplyTT @x1 @x4))))
                  ;; def=PulseCore.Atomic.fst(280,22-280,46); use=PulseCore.Atomic.fst(281,10-281,33)
                  (or
                   label_1
                   ;; def=PulseCore.Atomic.fst(280,22-280,46); use=PulseCore.Atomic.fst(281,10-281,33)
                   (Valid
                    ;; def=PulseCore.Atomic.fst(280,22-280,46); use=PulseCore.Atomic.fst(281,10-281,33)
                    (PulseCore.InstantiatedSemantics.slprop_equiv
                     (ApplyTT @x1 @x4)
                     (ApplyTT @x2 @x4)))))
                 :qid @query.4)))
              :qid @query.3)))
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

; QUERY ID: (PulseCore.Atomic.slprop_post_equiv_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Action.inv (Term Term) Term)
(declare-fun PulseCore.Action.invariant_name_identifies_invariant (Term Term Term) Term)
(declare-fun PulseCore.Action.iref () Term)
(declare-fun PulseCore.Action.sub (Universe Term Term Term Term Term Term Term Term) Term)
(declare-fun PulseCore.Atomic.slprop_post_equiv_intro (Universe Term Term Term Term) Term)
(declare-fun PulseCore.Atomic.sub_ghost (Universe Term Term Term Term Term Term Term Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.inv (Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.equiv (Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.later (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.slprop_equiv_refl (Term) Term)
(declare-fun Tm_abs_57aa91cd7046568eca0b24107ca5159b (Term Term Term) Term)
; x: t -> squash (p x == q x)
(declare-fun Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee (Term Term Term Universe) Term)
; _: Prims.unit -> slprop
(declare-fun Tm_arrow_ca67111ef0d44414d3c1b68fa1e46151 () Term)
(declare-fun Tm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4 (Term) Term)
(declare-fun Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 (Term Term Term) Term)
(declare-fun Tm_refine_a07e3f55c163c964db9fc5efc995355f (Universe Term Term) Term)
; interpretation_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee
;;; Fact-ids: Name PulseCore.Atomic.slprop_post_equiv_intro; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(279,29-279,81); use=PulseCore.Atomic.fst(279,57-279,81)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee @x1 @x2 @x3 @u4))
     (and
      ;; def=PulseCore.Atomic.fst(279,29-279,81); use=PulseCore.Atomic.fst(279,57-279,81)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x2 @x5 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.Atomic_interpretation_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee @x1 @x2 @x3 @u4)))
    :qid PulseCore.Atomic_interpretation_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee))
  :named PulseCore.Atomic_interpretation_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee))
; interpretation_Tm_arrow_ca67111ef0d44414d3c1b68fa1e46151
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.fork; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(76,19-119,25); use=PulseCore.InstantiatedSemantics.fsti(119,17-119,20)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ca67111ef0d44414d3c1b68fa1e46151)
     (and
      ;; def=PulseCore.InstantiatedSemantics.fsti(76,19-119,25); use=PulseCore.InstantiatedSemantics.fsti(119,17-119,20)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.unit)
         (HasType (ApplyTT @x0 @x1) PulseCore.InstantiatedSemantics.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_ca67111ef0d44414d3c1b68fa1e46151.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_ca67111ef0d44414d3c1b68fa1e46151))
    :qid PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_ca67111ef0d44414d3c1b68fa1e46151))
  :named PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_ca67111ef0d44414d3c1b68fa1e46151))
; Equation for PulseCore.Action.inv
;;; Fact-ids: Name PulseCore.Action.inv; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(136,4-136,7); use=PulseCore.Action.fsti(136,4-136,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.Action.inv @x0 @x1) (PulseCore.IndirectionTheorySep.inv @x0 @x1))
    :pattern ((PulseCore.Action.inv @x0 @x1))
    :qid equation_PulseCore.Action.inv))
  :named equation_PulseCore.Action.inv))
; Equation for PulseCore.Action.iref
;;; Fact-ids: Name PulseCore.Action.iref; Namespace PulseCore.Action
(assert
 (! (= PulseCore.Action.iref PulseCore.IndirectionTheorySep.iref)
  :named equation_PulseCore.Action.iref))
; Equation for PulseCore.Atomic.slprop_post_equiv_intro
;;; Fact-ids: Name PulseCore.Atomic.slprop_post_equiv_intro; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(279,4-279,27); use=PulseCore.Atomic.fst(279,4-279,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (PulseCore.Atomic.slprop_post_equiv_intro @u0 @x1 @x2 @x3 @x4) Tm_unit)
    :pattern ((PulseCore.Atomic.slprop_post_equiv_intro @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.Atomic.slprop_post_equiv_intro))
  :named equation_PulseCore.Atomic.slprop_post_equiv_intro))
; Equation for PulseCore.Atomic.sub_ghost
;;; Fact-ids: Name PulseCore.Atomic.sub_ghost; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(215,4-215,13); use=PulseCore.Atomic.fst(215,4-215,13)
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
   (! (=
     (PulseCore.Atomic.sub_ghost @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (FStar.Ghost.hide
      (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)
      (PulseCore.Action.act
       @u0
       (FStar.Ghost.erased @u0 @x1)
       PulseCore.Action.Ghost@tok
       @x2
       @x4
       (PulseCore.Atomic.as_ghost_post @u0 @x1 @x6))
      (PulseCore.Action.sub
       @u0
       (FStar.Ghost.erased @u0 @x1)
       @x3
       (PulseCore.Atomic.as_ghost_post @u0 @x1 @x5)
       PulseCore.Action.Ghost@tok
       @x2
       @x4
       (PulseCore.Atomic.as_ghost_post @u0 @x1 @x6)
       (FStar.Ghost.reveal
        (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)
        (PulseCore.Action.act
         @u0
         (FStar.Ghost.erased @u0 @x1)
         PulseCore.Action.Ghost@tok
         @x2
         @x3
         (PulseCore.Atomic.as_ghost_post @u0 @x1 @x5))
        @x9))))
    :pattern ((PulseCore.Atomic.sub_ghost @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid equation_PulseCore.Atomic.sub_ghost))
  :named equation_PulseCore.Atomic.sub_ghost))
; function token typing
;;; Fact-ids: Name PulseCore.Action.iref; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.iref (Tm_type U_zero))
  :named function_token_typing_PulseCore.Action.iref))
; haseq for Tm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4
;;; Fact-ids: Name PulseCore.Action.sub; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(120,4-120,43); use=PulseCore.Action.fsti(120,4-120,43)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4 @x0)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.InstantiatedSemantics.slprop)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4 @x0))))
    :qid haseqTm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4))
  :named haseqTm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4))
; haseq for Tm_refine_93485bae8aa169fc1f8442e19db0b2a4
;;; Fact-ids: Name PulseCore.Atomic.slprop_post_equiv_intro; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(279,69-279,81)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2))))
    :qid haseqTm_refine_93485bae8aa169fc1f8442e19db0b2a4))
  :named haseqTm_refine_93485bae8aa169fc1f8442e19db0b2a4))
; haseq for Tm_refine_a07e3f55c163c964db9fc5efc995355f
;;; Fact-ids: Name PulseCore.Action.sub; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(121,4-121,69); use=PulseCore.Action.fsti(121,4-121,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0)
       (Tm_refine_a07e3f55c163c964db9fc5efc995355f @u0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0)
       (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0)
        (Tm_refine_a07e3f55c163c964db9fc5efc995355f @u0 @x1 @x2))))
    :qid haseqTm_refine_a07e3f55c163c964db9fc5efc995355f))
  :named haseqTm_refine_a07e3f55c163c964db9fc5efc995355f))
; interpretation_Tm_abs_57aa91cd7046568eca0b24107ca5159b
;;; Fact-ids: Name PulseCore.Action.invariant_name_identifies_invariant; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(168,16-168,55); use=PulseCore.Action.fsti(168,16-168,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57aa91cd7046568eca0b24107ca5159b @x1 @x2 @x3) @x0)
     (PulseCore.InstantiatedSemantics.op_Star_Star
      (PulseCore.Action.inv @x1 @x2)
      (PulseCore.InstantiatedSemantics.op_Star_Star
       (PulseCore.Action.inv @x1 @x3)
       (PulseCore.InstantiatedSemantics.later (PulseCore.InstantiatedSemantics.equiv @x2 @x3)))))
    :pattern ((ApplyTT (Tm_abs_57aa91cd7046568eca0b24107ca5159b @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57aa91cd7046568eca0b24107ca5159b))
  :named interpretation_Tm_abs_57aa91cd7046568eca0b24107ca5159b))
; kinding_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee
;;; Fact-ids: Name PulseCore.Atomic.slprop_post_equiv_intro; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(279,29-279,81); use=PulseCore.Atomic.fst(279,57-279,81)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee))
  :named kinding_Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee))
; kinding_Tm_arrow_ca67111ef0d44414d3c1b68fa1e46151
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.fork; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (HasType
   Tm_arrow_ca67111ef0d44414d3c1b68fa1e46151
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_ca67111ef0d44414d3c1b68fa1e46151))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Action.sub; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(120,4-120,43); use=PulseCore.Action.fsti(120,4-120,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4 @x2))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.InstantiatedSemantics.slprop)
      ;; def=PulseCore.Action.fsti(120,19-120,40); use=PulseCore.Action.fsti(120,19-120,40)
      (Valid
       ;; def=PulseCore.Action.fsti(120,19-120,40); use=PulseCore.Action.fsti(120,19-120,40)
       (PulseCore.InstantiatedSemantics.slprop_equiv @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4 @x2)))
    :qid refinement_interpretation_Tm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4))
  :named refinement_interpretation_Tm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Atomic.slprop_post_equiv_intro; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(279,69-279,81)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(279,69-279,81)
      (= (ApplyTT @x2 @x3) (ApplyTT @x4 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
  :named refinement_interpretation_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Action.sub; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(121,4-121,69); use=PulseCore.Action.fsti(121,4-121,69)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a07e3f55c163c964db9fc5efc995355f @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x3 @u2))
      ;; def=PulseCore.Action.fsti(121,25-121,66); use=PulseCore.Action.fsti(121,25-121,66)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=PulseCore.Action.fsti(121,35-121,66); use=PulseCore.Action.fsti(121,35-121,66)
         (Valid
          ;; def=PulseCore.Action.fsti(121,35-121,66); use=PulseCore.Action.fsti(121,35-121,66)
          (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x4 @x5) (ApplyTT @x1 @x5))))
        :qid refinement_interpretation_Tm_refine_a07e3f55c163c964db9fc5efc995355f.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a07e3f55c163c964db9fc5efc995355f @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a07e3f55c163c964db9fc5efc995355f))
  :named refinement_interpretation_Tm_refine_a07e3f55c163c964db9fc5efc995355f))
; refinement kinding
;;; Fact-ids: Name PulseCore.Action.sub; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(120,4-120,43); use=PulseCore.Action.fsti(120,4-120,43)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4))
  :named refinement_kinding_Tm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4))
; refinement kinding
;;; Fact-ids: Name PulseCore.Atomic.slprop_post_equiv_intro; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(279,69-279,81)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
  :named refinement_kinding_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
; refinement kinding
;;; Fact-ids: Name PulseCore.Action.sub; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(121,4-121,69); use=PulseCore.Action.fsti(121,4-121,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_a07e3f55c163c964db9fc5efc995355f @u0 @x1 @x2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0)))
    :pattern
     ((HasType
       (Tm_refine_a07e3f55c163c964db9fc5efc995355f @u0 @x1 @x2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0))))
    :qid refinement_kinding_Tm_refine_a07e3f55c163c964db9fc5efc995355f))
  :named refinement_kinding_Tm_refine_a07e3f55c163c964db9fc5efc995355f))
; free var typing
;;; Fact-ids: Name PulseCore.Action.inv; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(136,4-136,7); use=PulseCore.Action.fsti(136,4-136,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 PulseCore.Action.iref) (HasType @x1 PulseCore.InstantiatedSemantics.slprop))
     (HasType (PulseCore.Action.inv @x0 @x1) PulseCore.InstantiatedSemantics.slprop))
    :pattern ((PulseCore.Action.inv @x0 @x1))
    :qid typing_PulseCore.Action.inv))
  :named typing_PulseCore.Action.inv))
; free var typing
;;; Fact-ids: Name PulseCore.Action.invariant_name_identifies_invariant; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(161,4-161,39); use=PulseCore.Action.fsti(161,4-161,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x1 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x2 PulseCore.Action.iref))
     (HasType
      (PulseCore.Action.invariant_name_identifies_invariant @x0 @x1 @x2)
      (PulseCore.Action.act
       U_zero
       Prims.unit
       PulseCore.Action.Ghost@tok
       (PulseCore.Action.emp_inames Dummy_value)
       (PulseCore.InstantiatedSemantics.op_Star_Star
        (PulseCore.Action.inv @x2 @x0)
        (PulseCore.Action.inv @x2 @x1))
       (Tm_abs_57aa91cd7046568eca0b24107ca5159b @x2 @x0 @x1))))
    :pattern ((PulseCore.Action.invariant_name_identifies_invariant @x0 @x1 @x2))
    :qid typing_PulseCore.Action.invariant_name_identifies_invariant))
  :named typing_PulseCore.Action.invariant_name_identifies_invariant))
; free var typing
;;; Fact-ids: Name PulseCore.Action.iref; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.iref (Tm_type U_zero)) :named typing_PulseCore.Action.iref))
; free var typing
;;; Fact-ids: Name PulseCore.Action.sub; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(114,4-114,7); use=PulseCore.Action.fsti(114,4-114,7)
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
      (HasType @x2 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x3 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0))
      (HasType @x4 PulseCore.Action.reifiability)
      (HasType @x5 PulseCore.Action.inames)
      (HasType @x6 (Tm_refine_69d7b9af5b5d7df56a2aa31ebb511ee4 @x2))
      (HasType @x7 (Tm_refine_a07e3f55c163c964db9fc5efc995355f @u0 @x1 @x3))
      (HasType @x8 (PulseCore.Action.act @u0 @x1 @x4 @x5 @x2 @x3)))
     (HasType
      (PulseCore.Action.sub @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (PulseCore.Action.act @u0 @x1 @x4 @x5 @x6 @x7)))
    :pattern ((PulseCore.Action.sub @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_PulseCore.Action.sub))
  :named typing_PulseCore.Action.sub))
; free var typing
;;; Fact-ids: Name PulseCore.Atomic.slprop_post_equiv_intro; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(279,4-279,27); use=PulseCore.Atomic.fst(279,4-279,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0))
      (HasType @x3 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0))
      (HasType @x4 (Tm_arrow_60f1e7c446a82a3c8fccdceb436717ee @x1 @x2 @x3 @u0)))
     (HasType
      (PulseCore.Atomic.slprop_post_equiv_intro @u0 @x1 @x2 @x3 @x4)
      (Prims.squash (PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3))))
    :pattern ((PulseCore.Atomic.slprop_post_equiv_intro @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Atomic.slprop_post_equiv_intro))
  :named typing_PulseCore.Atomic.slprop_post_equiv_intro))
; free var typing
;;; Fact-ids: Name PulseCore.Atomic.sub_ghost; Namespace PulseCore.Atomic
(assert
 (! ;; def=PulseCore.Atomic.fst(215,4-215,13); use=PulseCore.Atomic.fst(215,4-215,13)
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
      (HasType @x2 PulseCore.Action.inames)
      (HasType @x3 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x4 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x5 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0))
      (HasType @x6 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u0))
      (HasType @x7 (Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv @x3 @x4)))
      (HasType
       @x8
       (Prims.squash (PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x5 @x6)))
      (HasType @x9 (PulseCore.Atomic.stt_ghost @u0 @x1 @x2 @x3 @x5)))
     (HasType
      (PulseCore.Atomic.sub_ghost @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (PulseCore.Atomic.stt_ghost @u0 @x1 @x2 @x4 @x6)))
    :pattern ((PulseCore.Atomic.sub_ghost @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid typing_PulseCore.Atomic.sub_ghost))
  :named typing_PulseCore.Atomic.sub_ghost))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.inv; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(264,4-264,7); use=PulseCore.IndirectionTheorySep.fsti(264,4-264,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.iref)
      (HasType @x1 PulseCore.IndirectionTheorySep.slprop))
     (HasType (PulseCore.IndirectionTheorySep.inv @x0 @x1) PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.IndirectionTheorySep.inv @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.inv))
  :named typing_PulseCore.IndirectionTheorySep.inv))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(30,4-30,9); use=PulseCore.InstantiatedSemantics.fsti(30,4-30,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.InstantiatedSemantics.slprop)
      (HasType @x1 PulseCore.InstantiatedSemantics.slprop))
     (HasType (PulseCore.InstantiatedSemantics.equiv @x0 @x1) PulseCore.InstantiatedSemantics.slprop))
    :pattern ((PulseCore.InstantiatedSemantics.equiv @x0 @x1))
    :qid typing_PulseCore.InstantiatedSemantics.equiv))
  :named typing_PulseCore.InstantiatedSemantics.equiv))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.later; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(29,4-29,9); use=PulseCore.InstantiatedSemantics.fsti(29,4-29,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.InstantiatedSemantics.slprop)
     (HasType (PulseCore.InstantiatedSemantics.later @x0) PulseCore.InstantiatedSemantics.slprop))
    :pattern ((PulseCore.InstantiatedSemantics.later @x0))
    :qid typing_PulseCore.InstantiatedSemantics.later))
  :named typing_PulseCore.InstantiatedSemantics.later))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_equiv_refl; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(53,4-53,21); use=PulseCore.InstantiatedSemantics.fsti(53,4-53,21)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.InstantiatedSemantics.slprop)
     (HasType
      (PulseCore.InstantiatedSemantics.slprop_equiv_refl @x0)
      (Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x0))))
    :pattern ((PulseCore.InstantiatedSemantics.slprop_equiv_refl @x0))
    :qid typing_PulseCore.InstantiatedSemantics.slprop_equiv_refl))
  :named typing_PulseCore.InstantiatedSemantics.slprop_equiv_refl))
; typing_Tm_abs_57aa91cd7046568eca0b24107ca5159b
;;; Fact-ids: Name PulseCore.Action.invariant_name_identifies_invariant; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(168,16-168,55); use=PulseCore.Action.fsti(168,16-168,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57aa91cd7046568eca0b24107ca5159b @x0 @x1 @x2)
     Tm_arrow_ca67111ef0d44414d3c1b68fa1e46151)
    :pattern ((Tm_abs_57aa91cd7046568eca0b24107ca5159b @x0 @x1 @x2))
    :qid typing_Tm_abs_57aa91cd7046568eca0b24107ca5159b))
  :named typing_Tm_abs_57aa91cd7046568eca0b24107ca5159b))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ea793f93c1dd35ee544eec2c74cba378 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fsti(291,6-291,25); use=PulseCore.Atomic.fst(283,4-283,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ea793f93c1dd35ee544eec2c74cba378 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ea793f93c1dd35ee544eec2c74cba378 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ea793f93c1dd35ee544eec2c74cba378))
  :named refinement_kinding_Tm_refine_ea793f93c1dd35ee544eec2c74cba378))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fsti(291,6-291,25); use=PulseCore.Atomic.fst(283,4-283,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ea793f93c1dd35ee544eec2c74cba378 @x2))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.Action.iref)
      ;; def=PulseCore.Atomic.fsti(291,16-291,22); use=PulseCore.Atomic.fst(283,4-283,39)
      (= @x2 @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ea793f93c1dd35ee544eec2c74cba378 @x2)))
    :qid refinement_interpretation_Tm_refine_ea793f93c1dd35ee544eec2c74cba378))
  :named refinement_interpretation_Tm_refine_ea793f93c1dd35ee544eec2c74cba378))
; haseq for Tm_refine_ea793f93c1dd35ee544eec2c74cba378
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fsti(291,6-291,25); use=PulseCore.Atomic.fst(283,4-283,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ea793f93c1dd35ee544eec2c74cba378 @x0)))
     (Valid (Prims.hasEq U_zero PulseCore.Action.iref)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ea793f93c1dd35ee544eec2c74cba378 @x0))))
    :qid haseqTm_refine_ea793f93c1dd35ee544eec2c74cba378))
  :named haseqTm_refine_ea793f93c1dd35ee544eec2c74cba378))
(declare-fun Tm_refine_d6205b3bfaeafa70e9096a2f8af76dc6 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(284,2-285,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_d6205b3bfaeafa70e9096a2f8af76dc6 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d6205b3bfaeafa70e9096a2f8af76dc6 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d6205b3bfaeafa70e9096a2f8af76dc6))
  :named refinement_kinding_Tm_refine_d6205b3bfaeafa70e9096a2f8af76dc6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(284,2-285,70)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d6205b3bfaeafa70e9096a2f8af76dc6 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(284,2-285,70)
      (=
       (PulseCore.InstantiatedSemantics.op_Star_Star
        (PulseCore.Action.inv @x2 @x3)
        (PulseCore.InstantiatedSemantics.op_Star_Star
         (PulseCore.Action.inv @x2 @x4)
         (PulseCore.InstantiatedSemantics.later (PulseCore.InstantiatedSemantics.equiv @x3 @x4))))
       (PulseCore.InstantiatedSemantics.op_Star_Star
        (PulseCore.Action.inv @x2 @x3)
        (PulseCore.InstantiatedSemantics.op_Star_Star
         (PulseCore.Action.inv @x5 @x4)
         (PulseCore.InstantiatedSemantics.later (PulseCore.InstantiatedSemantics.equiv @x3 @x4)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d6205b3bfaeafa70e9096a2f8af76dc6 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_d6205b3bfaeafa70e9096a2f8af76dc6))
  :named refinement_interpretation_Tm_refine_d6205b3bfaeafa70e9096a2f8af76dc6))
; haseq for Tm_refine_d6205b3bfaeafa70e9096a2f8af76dc6
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(284,2-285,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d6205b3bfaeafa70e9096a2f8af76dc6 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_d6205b3bfaeafa70e9096a2f8af76dc6 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_d6205b3bfaeafa70e9096a2f8af76dc6))
  :named haseqTm_refine_d6205b3bfaeafa70e9096a2f8af76dc6))
; x: unit   -> squash (A.inv i p ** A.inv i q ** I.later (I.equiv p q) ==         A.inv i p ** A.inv j q ** I.later (I.equiv p q))
(declare-fun Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a (Term Term Term Term) Term)
; kinding_Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Action.fsti(164,6-164,10); use=PulseCore.Atomic.fst(284,2-285,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a))
  :named kinding_Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Action.fsti(164,6-164,10); use=PulseCore.Atomic.fst(284,2-285,70)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a @x2 @x3 @x4 @x5)))
    :qid PulseCore.Atomic_pre_typing_Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a))
  :named PulseCore.Atomic_pre_typing_Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a))
; interpretation_Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Action.fsti(164,6-164,10); use=PulseCore.Atomic.fst(284,2-285,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a @x1 @x2 @x3 @x4))
     (and
      ;; def=PulseCore.Action.fsti(164,6-164,10); use=PulseCore.Atomic.fst(284,2-285,70)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType (ApplyTT @x0 @x5) (Tm_refine_d6205b3bfaeafa70e9096a2f8af76dc6 @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.Atomic_interpretation_Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a @x1 @x2 @x3 @x4)))
    :qid PulseCore.Atomic_interpretation_Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a))
  :named PulseCore.Atomic_interpretation_Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a))



(declare-fun Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6 (Term Term Term Term) Term)
; typing_Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fsti(296,14-296,75); use=PulseCore.Atomic.fst(284,2-285,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6 @x0 @x1 @x2 @x3)
     Tm_arrow_ca67111ef0d44414d3c1b68fa1e46151)
    :pattern ((Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6 @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6))
  :named typing_Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6))
; interpretation_Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fsti(296,14-296,75); use=PulseCore.Atomic.fst(284,2-285,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6 @x1 @x2 @x3 @x4) @x0)
     (PulseCore.InstantiatedSemantics.op_Star_Star
      (PulseCore.Action.inv @x1 @x2)
      (PulseCore.InstantiatedSemantics.op_Star_Star
       (PulseCore.Action.inv @x3 @x4)
       (PulseCore.InstantiatedSemantics.later (PulseCore.InstantiatedSemantics.equiv @x2 @x4)))))
    :pattern ((ApplyTT (Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6 @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6))
  :named interpretation_Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6))












(declare-fun Tm_abs_ae8fe5d0518eb027113b6f58f6c4d197 (Term Term Term Term) Term)
; typing_Tm_abs_ae8fe5d0518eb027113b6f58f6c4d197
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(284,73-284,75); use=PulseCore.Atomic.fst(284,73-284,75)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_ae8fe5d0518eb027113b6f58f6c4d197 @x0 @x1 @x2 @x3)
     (Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a @x0 @x1 @x2 @x3))
    :pattern ((Tm_abs_ae8fe5d0518eb027113b6f58f6c4d197 @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_ae8fe5d0518eb027113b6f58f6c4d197))
  :named typing_Tm_abs_ae8fe5d0518eb027113b6f58f6c4d197))
; interpretation_Tm_abs_ae8fe5d0518eb027113b6f58f6c4d197
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Atomic.fst(284,73-284,75); use=PulseCore.Atomic.fst(284,73-284,75)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (ApplyTT (Tm_abs_ae8fe5d0518eb027113b6f58f6c4d197 @x1 @x2 @x3 @x4) @x0) Tm_unit)
    :pattern ((ApplyTT (Tm_abs_ae8fe5d0518eb027113b6f58f6c4d197 @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_ae8fe5d0518eb027113b6f58f6c4d197))
  :named interpretation_Tm_abs_ae8fe5d0518eb027113b6f58f6c4d197))


; Encoding query formula : forall (p: PulseCore.InstantiatedSemantics.slprop)
;   (q: PulseCore.InstantiatedSemantics.slprop)
;   (i: PulseCore.Action.iref)
;   (j: PulseCore.Action.iref{i == j}).
;   (* - Could not prove post-condition *)
;   forall (b:
;     Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv (PulseCore.Action.inv i p **
;             PulseCore.Action.inv i q)
;           (PulseCore.Action.inv i p ** PulseCore.Action.inv i q))).
;     (forall (x: Prims.unit).
;         (* - Could not prove post-condition *)
;         PulseCore.Action.inv i p **
;         PulseCore.Action.inv i q **
;         PulseCore.InstantiatedSemantics.later (PulseCore.InstantiatedSemantics.equiv p q) ==
;         PulseCore.Action.inv i p **
;         PulseCore.Action.inv j q **
;         PulseCore.InstantiatedSemantics.later (PulseCore.InstantiatedSemantics.equiv p q)) /\
;     (forall (any_result:
;         (x: Prims.unit
;             -> Prims.squash (PulseCore.Action.inv i p **
;                   PulseCore.Action.inv i q **
;                   PulseCore.InstantiatedSemantics.later (PulseCore.InstantiatedSemantics.equiv p q) ==
;                   PulseCore.Action.inv i p **
;                   PulseCore.Action.inv j q **
;                   PulseCore.InstantiatedSemantics.later (PulseCore.InstantiatedSemantics.equiv p q))
;         ))
;         (any_result:
;         Prims.squash (PulseCore.InstantiatedSemantics.slprop_post_equiv (fun _ ->
;                   PulseCore.Action.inv i p **
;                   PulseCore.Action.inv i q **
;                   PulseCore.InstantiatedSemantics.later (PulseCore.InstantiatedSemantics.equiv p q))
;               (fun _ ->
;                   PulseCore.Action.inv i p **
;                   PulseCore.Action.inv j q **
;                   PulseCore.InstantiatedSemantics.later (PulseCore.InstantiatedSemantics.equiv p q))
;           ))
;         (any_result:
;         PulseCore.Atomic.stt_ghost Prims.unit
;           PulseCore.Action.emp_inames
;           (PulseCore.Action.inv i p ** PulseCore.Action.inv i q)
;           (fun _ ->
;               PulseCore.Action.inv i p **
;               PulseCore.Action.inv j q **
;               PulseCore.InstantiatedSemantics.later (PulseCore.InstantiatedSemantics.equiv p q))).
;         PulseCore.Atomic.sub_ghost (PulseCore.Action.inv i p ** PulseCore.Action.inv i q)
;           (fun _ ->
;               PulseCore.Action.inv i p **
;               PulseCore.Action.inv j q **
;               PulseCore.InstantiatedSemantics.later (PulseCore.InstantiatedSemantics.equiv p q))
;           (PulseCore.InstantiatedSemantics.slprop_equiv_refl (PulseCore.Action.inv i p **
;                 PulseCore.Action.inv i q))
;           (PulseCore.Atomic.slprop_post_equiv_intro (fun _ -> ()))
;           (PulseCore.Atomic.lift_neutral_ghost (PulseCore.Action.invariant_name_identifies_invariant
;                   p
;                   q
;                   i)) ==
;         any_result ==>
;         i == j)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let invariant_name_identifies_invariant’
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
       (HasType @x0 PulseCore.InstantiatedSemantics.slprop)
       (HasType @x1 PulseCore.InstantiatedSemantics.slprop)
       (HasType @x2 PulseCore.Action.iref)
       (HasType @x3 (Tm_refine_ea793f93c1dd35ee544eec2c74cba378 @x2)))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.Atomic.fst(284,2-285,70)
      (forall ((@x4 Term))
       (! (implies
         (HasType
          @x4
          (Prims.squash
           (PulseCore.InstantiatedSemantics.slprop_equiv
            (PulseCore.InstantiatedSemantics.op_Star_Star
             (PulseCore.Action.inv @x2 @x0)
             (PulseCore.Action.inv @x2 @x1))
            (PulseCore.InstantiatedSemantics.op_Star_Star
             (PulseCore.Action.inv @x2 @x0)
             (PulseCore.Action.inv @x2 @x1)))))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.Atomic.fst(284,2-285,70)
         (and
          ;; def=PulseCore.Atomic.fst(284,2-285,70); use=PulseCore.Atomic.fst(284,2-285,70)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 Prims.unit)
             ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(284,73-284,75)
             (or
              label_1
              ;; def=PulseCore.Atomic.fst(279,69-279,81); use=PulseCore.Atomic.fst(284,73-284,75)
              (=
               (PulseCore.InstantiatedSemantics.op_Star_Star
                (PulseCore.Action.inv @x2 @x0)
                (PulseCore.InstantiatedSemantics.op_Star_Star
                 (PulseCore.Action.inv @x2 @x1)
                 (PulseCore.InstantiatedSemantics.later
                  (PulseCore.InstantiatedSemantics.equiv @x0 @x1))))
               (PulseCore.InstantiatedSemantics.op_Star_Star
                (PulseCore.Action.inv @x2 @x0)
                (PulseCore.InstantiatedSemantics.op_Star_Star
                 (PulseCore.Action.inv @x3 @x1)
                 (PulseCore.InstantiatedSemantics.later
                  (PulseCore.InstantiatedSemantics.equiv @x0 @x1)))))))
            :qid @query.2))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(284,2-285,70)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (Tm_arrow_9bea5d306e22f84a9fc94cd84de9300a @x2 @x0 @x1 @x3))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(284,2-285,70)
             (forall ((@x6 Term))
              (! (implies
                (HasType
                 @x6
                 (Prims.squash
                  (PulseCore.InstantiatedSemantics.slprop_post_equiv
                   U_zero
                   Prims.unit
                   (Tm_abs_57aa91cd7046568eca0b24107ca5159b @x2 @x0 @x1)
                   (Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6 @x2 @x0 @x3 @x1))))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(284,2-285,70)
                (forall ((@x7 Term))
                 (! (implies
                   (and
                    (HasType
                     @x7
                     (PulseCore.Atomic.stt_ghost
                      U_zero
                      Prims.unit
                      (PulseCore.Action.emp_inames Dummy_value)
                      (PulseCore.InstantiatedSemantics.op_Star_Star
                       (PulseCore.Action.inv @x2 @x0)
                       (PulseCore.Action.inv @x2 @x1))
                      (Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6 @x2 @x0 @x3 @x1)))
                    ;; def=PulseCore.Atomic.fsti(292,2-296,76); use=PulseCore.Atomic.fst(284,2-285,70)
                    (=
                     (PulseCore.Atomic.sub_ghost
                      U_zero
                      Prims.unit
                      (PulseCore.Action.emp_inames Dummy_value)
                      (PulseCore.InstantiatedSemantics.op_Star_Star
                       (PulseCore.Action.inv @x2 @x0)
                       (PulseCore.Action.inv @x2 @x1))
                      (PulseCore.InstantiatedSemantics.op_Star_Star
                       (PulseCore.Action.inv @x2 @x0)
                       (PulseCore.Action.inv @x2 @x1))
                      (Tm_abs_57aa91cd7046568eca0b24107ca5159b @x2 @x0 @x1)
                      (Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6 @x2 @x0 @x3 @x1)
                      (PulseCore.InstantiatedSemantics.slprop_equiv_refl
                       (PulseCore.InstantiatedSemantics.op_Star_Star
                        (PulseCore.Action.inv @x2 @x0)
                        (PulseCore.Action.inv @x2 @x1)))
                      (PulseCore.Atomic.slprop_post_equiv_intro
                       U_zero
                       Prims.unit
                       (Tm_abs_57aa91cd7046568eca0b24107ca5159b @x2 @x0 @x1)
                       (Tm_abs_2fd8e5392d269f5538a36797dbf5f1c6 @x2 @x0 @x3 @x1)
                       (Tm_abs_ae8fe5d0518eb027113b6f58f6c4d197 @x2 @x0 @x1 @x3))
                      (PulseCore.Atomic.lift_neutral_ghost
                       U_zero
                       Prims.unit
                       (PulseCore.Action.emp_inames Dummy_value)
                       (PulseCore.InstantiatedSemantics.op_Star_Star
                        (PulseCore.Action.inv @x2 @x0)
                        (PulseCore.Action.inv @x2 @x1))
                       (Tm_abs_57aa91cd7046568eca0b24107ca5159b @x2 @x0 @x1)
                       (PulseCore.Action.invariant_name_identifies_invariant @x0 @x1 @x2)))
                     @x7))
                   ;; def=PulseCore.Atomic.fst(283,44-283,47); use=PulseCore.Atomic.fst(284,2-285,70)
                   (or
                    label_2
                    ;; def=PulseCore.Atomic.fst(283,44-283,47); use=PulseCore.Atomic.fst(284,2-285,70)
                    (= @x2 @x3)))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))))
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

; QUERY ID: (PulseCore.Atomic.invariant_name_identifies_invariant, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.PCM.Mkpcm (Universe Term Term Term Term Term Term Term) Term)
; Constructor
(declare-fun FStar.PCM.Mkpcm_ (Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@0 (Term) Universe)
; Projector
(declare-fun FStar.PCM.Mkpcm_@a (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@assoc (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@assoc_r (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@comm (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@is_unit (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@p (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@refine (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@0 (Term) Universe)
; Projector
(declare-fun FStar.PCM.Mkpcm__@a (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@composable (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@one (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@op (Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__composable (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__composable@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__one (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__op (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__op@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.frame_compatible (Universe Term Term Term Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_l (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_r (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_commutative (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_is_unit (Universe Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.PCM.pcm (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm@tok (Universe) Term)
; Constructor
(declare-fun FStar.PCM.pcm_ (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm_@tok (Universe) Term)
(declare-fun FStar.PCM.symrel (Universe Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun PulseCore.Action.core_ref () Term)
(declare-fun PulseCore.Action.ref (Term Term) Term)
(declare-fun Tm_abs_5e34088d98854349f5dae273d3b32bf5 (Term Universe Term Term Term Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
; projectee: pcm' a -> symrel a
(declare-fun Tm_arrow_c71e8e57f344346f459228466fb8d275 (Universe) Term)
; x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_da5936f5874c2d80cb185c7556127efb (Term Universe Term) Term)
; x: a -> y: a{p.composable x y} -> FStar.Pervasives.Lemma (ensures p.op x y == p.op y x)
(declare-fun Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d (Term Universe Term) Term)
; x: a -> y: a -> z: a{p.composable x y /\ p.composable (p.op x y) z}   -> FStar.Pervasives.Lemma     (ensures p.composable y z /\ p.composable x (p.op y z) /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_e14da214a54226494910be7e049c0cf9 (Term Universe Term) Term)
; x: a -> y: a{composable x y} -> a
(declare-fun Tm_arrow_e1534e83cb62e69f328ebb02235e963c (Term Universe Term) Term)
; v: a{FStar.PCM.compatible p x v}   -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y})
(declare-fun Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 (Term Term Term) Term)
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_288b5263d3f444bbe97f69b0495e7f3f (Term Term Term) Term)
(declare-fun Tm_refine_2938df0be801376734534e8879beb538 (Term Term Term Term) Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b3be515311eee7f08aff94811f4ec7b1 (Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_e999f29571cb29862018b18f47c1eeaf (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca (Universe Term Term Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.PCM.Mkpcm ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 167)
  (=
   __@x0
   (FStar.PCM.Mkpcm
    (FStar.PCM.Mkpcm_@0 __@x0)
    (FStar.PCM.Mkpcm_@a __@x0)
    (FStar.PCM.Mkpcm_@p __@x0)
    (FStar.PCM.Mkpcm_@comm __@x0)
    (FStar.PCM.Mkpcm_@assoc __@x0)
    (FStar.PCM.Mkpcm_@assoc_r __@x0)
    (FStar.PCM.Mkpcm_@is_unit __@x0)
    (FStar.PCM.Mkpcm_@refine __@x0)))))
; Discriminator definition
(define-fun is-FStar.PCM.Mkpcm_ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 116)
  (=
   __@x0
   (FStar.PCM.Mkpcm_
    (FStar.PCM.Mkpcm__@0 __@x0)
    (FStar.PCM.Mkpcm__@a __@x0)
    (FStar.PCM.Mkpcm__@composable __@x0)
    (FStar.PCM.Mkpcm__@op __@x0)
    (FStar.PCM.Mkpcm__@one __@x0)))))
; kick_partial_app
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0188c35ba3956c60a28b023493638fb7))
  :named @kick_partial_app_0188c35ba3956c60a28b023493638fb7))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
  :named @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.sel_v; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_1a06553f91865bb843a93bf80dfb244d))
  :named @kick_partial_app_1a06553f91865bb843a93bf80dfb244d))
; kick_partial_app
;;; Fact-ids: Name PulseCore.MemoryAlt.alloc_action; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_1a272966e2db822ea1114c76f8aefa1e))
  :named @kick_partial_app_1a272966e2db822ea1114c76f8aefa1e))
; kick_partial_app
;;; Fact-ids: Name PulseCore.MemoryAlt.ghost_read; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_203e68d1a0314ac3cf3d886b18e57f6d))
  :named @kick_partial_app_203e68d1a0314ac3cf3d886b18e57f6d))
; kick_partial_app
;;; Fact-ids: Name PulseCore.BaseHeapSig.ghost_read; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_2ac233f1c6cee97e3f786bdcb19aafc3))
  :named @kick_partial_app_2ac233f1c6cee97e3f786bdcb19aafc3))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_335fda1b48d36a3424186cffa635ae8d))
  :named @kick_partial_app_335fda1b48d36a3424186cffa635ae8d))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_436db091fc4b2d56197d3841696181df))
  :named @kick_partial_app_436db091fc4b2d56197d3841696181df))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_subframe; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
  :named @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_45afe2678f3414e63b2e7eb69ecddacc))
  :named @kick_partial_app_45afe2678f3414e63b2e7eb69ecddacc))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.upd_action; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_6fa2ebc6a9c778cf6b31ffddfc3e3608))
  :named @kick_partial_app_6fa2ebc6a9c778cf6b31ffddfc3e3608))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_771bb4582ca119ee2ee1395d0ea2d5ee))
  :named @kick_partial_app_771bb4582ca119ee2ee1395d0ea2d5ee))
; kick_partial_app
;;; Fact-ids: Name PulseCore.BaseHeapSig.read; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_794e59a8c3f07151669821a9246cf45f))
  :named @kick_partial_app_794e59a8c3f07151669821a9246cf45f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.compose_frame_preserving_updates; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_82b53343c57e4526ce04778d45967c33))
  :named @kick_partial_app_82b53343c57e4526ce04778d45967c33))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.no_op_is_frame_preserving; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
  :named @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_95fe4ee9ca85a4800072dfe9b58cae5f))
  :named @kick_partial_app_95fe4ee9ca85a4800072dfe9b58cae5f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_9ccdf930e1b77ca6b448205da2711b53))
  :named @kick_partial_app_9ccdf930e1b77ca6b448205da2711b53))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_b1d19268ee005db70d79125407c35261))
  :named @kick_partial_app_b1d19268ee005db70d79125407c35261))
; kick_partial_app
;;; Fact-ids: Name PulseCore.BaseHeapSig.ghost_extend; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_c39076fa290e29366cca205f10ef6c9e))
  :named @kick_partial_app_c39076fa290e29366cca205f10ef6c9e))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c5d68eb3438047083f46dbafca626914))
  :named @kick_partial_app_c5d68eb3438047083f46dbafca626914))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c7c6d078d7716cd3715265ca8fa0ce55))
  :named @kick_partial_app_c7c6d078d7716cd3715265ca8fa0ce55))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Action.alloc; Namespace PulseCore.Action
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_d097489f0f849a80a71bc5d83f9445e5))
  :named @kick_partial_app_d097489f0f849a80a71bc5d83f9445e5))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
  :named @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
  :named @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.select_refine; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e75b4260aba9d821ad83dad6f04acda1))
  :named @kick_partial_app_e75b4260aba9d821ad83dad6f04acda1))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap2.ghost_read; Namespace PulseCore.Heap2
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e868b1b2bbc93b3dfd243e3dd043f84b))
  :named @kick_partial_app_e868b1b2bbc93b3dfd243e3dd043f84b))
; interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
; interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x1 @x3 @x5 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.2))
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
; interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u1))
     (and
      ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm_ @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x2 @u1 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u1))
     (and
      ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm_ @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (FStar.PCM.symrel @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x1 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
  :named FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
; interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x1 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x1 @x3 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
  :named FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
; interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x1 @x3 @x4 @x5)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x1 @x3 @x5 @x6 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.2))
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9))
  :named FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9))
; interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
  :named FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
; interpretation_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(232,8-234,57); use=PulseCore.Action.fsti(232,8-234,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x1 @x2 @x3))
     ;; def=PulseCore.Action.fsti(232,8-234,57); use=PulseCore.Action.fsti(232,8-234,57)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x1 @x2 @x3))
        (HasType (ApplyTT @x0 @x4) (Tm_refine_2938df0be801376734534e8879beb538 @x1 @x2 @x4 @x3)))
       :pattern ((ApplyTT @x0 @x4))
       :qid PulseCore.Action_interpretation_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x1 @x2 @x3)))
    :qid PulseCore.Action_interpretation_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5))
  :named PulseCore.Action_interpretation_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= 167 (Term_constr_id (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.PCM.Mkpcm))
  :named constructor_distinct_FStar.PCM.Mkpcm))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 116 (Term_constr_id (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.PCM.Mkpcm_))
  :named constructor_distinct_FStar.PCM.Mkpcm_))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 158 (Term_constr_id (FStar.PCM.pcm @u0 @x1)))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm))
  :named constructor_distinct_FStar.PCM.pcm))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 106 (Term_constr_id (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm_))
  :named constructor_distinct_FStar.PCM.pcm_))
; data constructor typing elim
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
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
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.PCM.pcm @u1 @x9))
     (and
      (HasTypeFuel @u0 @x9 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm_ @u1 @x9))
      (HasTypeFuel @u0 @x4 (FStar.PCM.lem_commutative @u1 @x9 @x3))
      (HasTypeFuel @u0 @x5 (FStar.PCM.lem_assoc_l @u1 @x9 @x3))
      (HasTypeFuel @u0 @x6 (FStar.PCM.lem_assoc_r @u1 @x9 @x3))
      (HasTypeFuel @u0 @x7 (FStar.PCM.lem_is_unit @u1 @x9 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x9 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.PCM.pcm @u1 @x9)))
    :qid data_elim_FStar.PCM.Mkpcm))
  :named data_elim_FStar.PCM.Mkpcm))
; data constructor typing elim
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.symrel @u1 @x6))
      (HasTypeFuel @u0 @x4 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x6 @u1 @x3))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6)))
    :qid data_elim_FStar.PCM.Mkpcm_))
  :named data_elim_FStar.PCM.Mkpcm_))
; data constructor typing intro
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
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
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm_ @u1 @x2))
      (HasTypeFuel @u0 @x4 (FStar.PCM.lem_commutative @u1 @x2 @x3))
      (HasTypeFuel @u0 @x5 (FStar.PCM.lem_assoc_l @u1 @x2 @x3))
      (HasTypeFuel @u0 @x6 (FStar.PCM.lem_assoc_r @u1 @x2 @x3))
      (HasTypeFuel @u0 @x7 (FStar.PCM.lem_is_unit @u1 @x2 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
     (HasTypeFuel @u0 (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) (FStar.PCM.pcm @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) (FStar.PCM.pcm @u1 @x2)))
    :qid data_typing_intro_FStar.PCM.Mkpcm@tok))
  :named data_typing_intro_FStar.PCM.Mkpcm@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.symrel @u1 @x2))
      (HasTypeFuel @u0 @x4 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x2 @u1 @x3))
      (HasTypeFuel @u0 @x5 @x2))
     (HasTypeFuel @u0 (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x2)))
    :qid data_typing_intro_FStar.PCM.Mkpcm_@tok))
  :named data_typing_intro_FStar.PCM.Mkpcm_@tok))
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4)
     (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_FStar.PCM.compatible))
  :named defn_equation_FStar.PCM.compatible))
; Equation for FStar.PCM.frame_compatible
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.PCM.frame_compatible))
  :named defn_equation_FStar.PCM.frame_compatible))
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid equation_FStar.PCM.compatible.1)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.compatible))
  :named equation_FStar.PCM.compatible))
; Equation for FStar.PCM.composable
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.composable))
  :named equation_FStar.PCM.composable))
; Equation for FStar.PCM.frame_compatible
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
     ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
     (forall ((@x6 Term))
      (! (implies
        (and
         (HasType @x6 @x1)
         ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
         (Valid
          ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
          (FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
         ;; def=FStar.PCM.fst(143,12-143,29); use=FStar.PCM.fst(143,12-143,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6)))
        ;; def=FStar.PCM.fst(144,12-145,29); use=FStar.PCM.fst(144,12-145,29)
        (and
         ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
         (Valid
          ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
          (FStar.PCM.composable @u0 @x1 @x2 @x5 @x6))
         ;; def=FStar.PCM.fst(145,12-145,29); use=FStar.PCM.fst(145,12-145,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 @x5 @x6))))
       :pattern ((FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
       :qid equation_FStar.PCM.frame_compatible.1)))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.PCM.frame_compatible))
  :named equation_FStar.PCM.frame_compatible))
; Equation for FStar.PCM.lem_assoc_l
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,4-41,15); use=FStar.PCM.fst(41,4-41,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_assoc_l @u0 @x1 @x2) (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_assoc_l @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_assoc_l))
  :named equation_FStar.PCM.lem_assoc_l))
; Equation for FStar.PCM.lem_assoc_r
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,4-51,15); use=FStar.PCM.fst(51,4-51,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_assoc_r @u0 @x1 @x2) (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_assoc_r @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_assoc_r))
  :named equation_FStar.PCM.lem_assoc_r))
; Equation for FStar.PCM.lem_commutative
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,4-35,19); use=FStar.PCM.fst(35,4-35,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.lem_commutative @u0 @x1 @x2)
     (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_commutative @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_commutative))
  :named equation_FStar.PCM.lem_commutative))
; Equation for FStar.PCM.lem_is_unit
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,4-62,15); use=FStar.PCM.fst(62,4-62,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_is_unit @u0 @x1 @x2) (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_is_unit @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_is_unit))
  :named equation_FStar.PCM.lem_is_unit))
; Equation for FStar.PCM.op
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.op @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.op))
  :named equation_FStar.PCM.op))
; Equation for FStar.PCM.symrel
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.PCM.symrel @u0 @x1) (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid equation_FStar.PCM.symrel))
  :named equation_FStar.PCM.symrel))
; Equation for PulseCore.Action.ref
;;; Fact-ids: Name PulseCore.Action.ref; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(192,4-192,7); use=PulseCore.Action.fsti(192,4-192,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.Action.ref @x0 @x1) PulseCore.Action.core_ref)
    :pattern ((PulseCore.Action.ref @x0 @x1))
    :qid equation_PulseCore.Action.ref))
  :named equation_PulseCore.Action.ref))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 159 (Term_constr_id (FStar.PCM.pcm@tok @u0)))
    :pattern ((FStar.PCM.pcm@tok @u0))
    :qid fresh_token_FStar.PCM.pcm@tok))
  :named fresh_token_FStar.PCM.pcm@tok))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 107 (Term_constr_id (FStar.PCM.pcm_@tok @u0)))
    :pattern ((FStar.PCM.pcm_@tok @u0))
    :qid fresh_token_FStar.PCM.pcm_@tok))
  :named fresh_token_FStar.PCM.pcm_@tok))
; inversion axiom
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.PCM.pcm @u2 @x3))
     (and (is-FStar.PCM.Mkpcm @x1) (= @u2 (FStar.PCM.Mkpcm_@0 @x1)) (= @x3 (FStar.PCM.Mkpcm_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.PCM.pcm @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.PCM.pcm))
  :named fuel_guarded_inversion_FStar.PCM.pcm))
; inversion axiom
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.PCM.pcm_ @u2 @x3))
     (and
      (is-FStar.PCM.Mkpcm_ @x1)
      (= @u2 (FStar.PCM.Mkpcm__@0 @x1))
      (= @x3 (FStar.PCM.Mkpcm__@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.PCM.pcm_ @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.PCM.pcm_))
  :named fuel_guarded_inversion_FStar.PCM.pcm_))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0)
     (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm___item__composable))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm___item__composable))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm___item__op@tok @u0)
     (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm___item__op))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm___item__op))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0)
     (Tm_arrow_332060865f066facd747a5d9fce4066e @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
; function token typing
;;; Fact-ids: Name PulseCore.Action.core_ref; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.core_ref (Tm_type U_zero))
  :named function_token_typing_PulseCore.Action.core_ref))
; haseq for Tm_refine_008234c63858379db49cc5ea2545247b
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_008234c63858379db49cc5ea2545247b))
  :named haseqTm_refine_008234c63858379db49cc5ea2545247b))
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
; haseq for Tm_refine_288b5263d3f444bbe97f69b0495e7f3f
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(232,8-232,29); use=PulseCore.Action.fsti(232,8-232,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x0 @x1 @x2)))
     (Valid (Prims.hasEq (U_succ (U_succ (U_succ U_zero))) @x0)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ U_zero)))
        (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x0 @x1 @x2))))
    :qid haseqTm_refine_288b5263d3f444bbe97f69b0495e7f3f))
  :named haseqTm_refine_288b5263d3f444bbe97f69b0495e7f3f))
; haseq for Tm_refine_2938df0be801376734534e8879beb538
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(233,16-234,57); use=PulseCore.Action.fsti(233,16-234,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Tm_refine_2938df0be801376734534e8879beb538 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq (U_succ (U_succ (U_succ U_zero))) @x0)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ U_zero)))
        (Tm_refine_2938df0be801376734534e8879beb538 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2938df0be801376734534e8879beb538))
  :named haseqTm_refine_2938df0be801376734534e8879beb538))
; haseq for Tm_refine_b12092c65c1c48799fb8f0642b431935
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b12092c65c1c48799fb8f0642b431935))
  :named haseqTm_refine_b12092c65c1c48799fb8f0642b431935))
; haseq for Tm_refine_b36aec17ab518ffeb2440b8fbbd36093
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named haseqTm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; haseq for Tm_refine_b3be515311eee7f08aff94811f4ec7b1
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(235,6-235,43); use=PulseCore.Action.fsti(235,6-235,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x2)))
     (Valid (Prims.hasEq (U_succ (U_succ (U_succ U_zero))) @x0)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ U_zero)))
        (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x2))))
    :qid haseqTm_refine_b3be515311eee7f08aff94811f4ec7b1))
  :named haseqTm_refine_b3be515311eee7f08aff94811f4ec7b1))
; haseq for Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named haseqTm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; haseq for Tm_refine_b8db5a672f5081a8d8af76d8f5919128
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named haseqTm_refine_b8db5a672f5081a8d8af76d8f5919128))
; haseq for Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))))
    :qid haseqTm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named haseqTm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
; haseq for Tm_refine_e4bacacd37ffee86dbfec609a586dee4
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
; haseq for Tm_refine_e999f29571cb29862018b18f47c1eeaf
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named haseqTm_refine_e999f29571cb29862018b18f47c1eeaf))
; haseq for Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named haseqTm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (Prims.l_imp
      (Prims.l_and
       (FStar.PCM.composable @u2 @x1 @x3 (FStar.Ghost.reveal @u2 @x1 @x4) @x0)
       (Prims.eq2 @u2 @x1 @x5 (FStar.PCM.op @u2 @x1 @x3 (FStar.Ghost.reveal @u2 @x1 @x4) @x0)))
      (Prims.l_and
       (FStar.PCM.composable @u2 @x1 @x3 @x6 @x0)
       (Prims.eq2 @u2 @x1 @x5 (FStar.PCM.op @u2 @x1 @x3 @x6 @x0)))))
    :pattern ((ApplyTT (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
  :named interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
; interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (FStar.PCM.composable @u2 @x1 @x3 @x4 @x0)
      (Prims.eq2 @u2 @x1 (FStar.PCM.op @u2 @x1 @x3 @x0 @x4) @x5)))
    :pattern ((ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (and
   ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.PCM.pcm@tok @u0))
     :pattern ((FStar.PCM.pcm@tok @u0))
     :qid kinding_FStar.PCM.pcm@tok))
   ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.pcm @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.PCM.pcm @u0 @x1))
     :qid kinding_FStar.PCM.pcm@tok.1)))
  :named kinding_FStar.PCM.pcm@tok))
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (and
   ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.PCM.pcm_@tok @u0))
     :pattern ((FStar.PCM.pcm_@tok @u0))
     :qid kinding_FStar.PCM.pcm_@tok))
   ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.pcm_ @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.PCM.pcm_ @u0 @x1))
     :qid kinding_FStar.PCM.pcm_@tok.1)))
  :named kinding_FStar.PCM.pcm_@tok))
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
; kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
  :named kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
; kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
  :named kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
; kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9))
  :named kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9))
; kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
  :named kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
; kinding_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(232,8-234,57); use=PulseCore.Action.fsti(232,8-234,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ U_zero)))))
    :pattern
     ((HasType
       (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ U_zero))))))
    :qid kinding_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5))
  :named kinding_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5)))
     ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
     (forall ((@x6 Term))
      (! (implies
        (and
         (HasType @x6 @x1)
         ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
         (Valid
          ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
          (FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
         ;; def=FStar.PCM.fst(143,12-143,29); use=FStar.PCM.fst(143,12-143,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6)))
        ;; def=FStar.PCM.fst(144,12-145,29); use=FStar.PCM.fst(144,12-145,29)
        (and
         ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
         (Valid
          ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
          (FStar.PCM.composable @u0 @x1 @x2 @x5 @x6))
         ;; def=FStar.PCM.fst(145,12-145,29); use=FStar.PCM.fst(145,12-145,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 @x5 @x6))))
       :pattern ((FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
       :qid l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7.1)))
    :pattern
     ((Valid
       (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5))))
    :qid l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7))
  :named l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91.1)))
    :pattern
     ((Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4))))
    :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
  :named l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.Mkpcm_@p @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@p))
  :named proj_equation_FStar.PCM.Mkpcm_@p))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2) (FStar.PCM.Mkpcm_@refine @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@refine))
  :named proj_equation_FStar.PCM.Mkpcm_@refine))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2) (FStar.PCM.Mkpcm__@composable @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@composable))
  :named proj_equation_FStar.PCM.Mkpcm__@composable))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__one; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(31,2-31,5); use=FStar.PCM.fst(31,2-31,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2) (FStar.PCM.Mkpcm__@one @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@one))
  :named proj_equation_FStar.PCM.Mkpcm__@one))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2) (FStar.PCM.Mkpcm__@op @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@op))
  :named proj_equation_FStar.PCM.Mkpcm__@op))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@0 (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @u0)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@0))
  :named projection_inverse_FStar.PCM.Mkpcm_@0))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@a (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x1)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@a))
  :named projection_inverse_FStar.PCM.Mkpcm_@a))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@assoc (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x4)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@assoc))
  :named projection_inverse_FStar.PCM.Mkpcm_@assoc))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@assoc_r (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x5)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@assoc_r))
  :named projection_inverse_FStar.PCM.Mkpcm_@assoc_r))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@comm (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x3)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@comm))
  :named projection_inverse_FStar.PCM.Mkpcm_@comm))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@is_unit (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x6)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@is_unit))
  :named projection_inverse_FStar.PCM.Mkpcm_@is_unit))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@p (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x2)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@p))
  :named projection_inverse_FStar.PCM.Mkpcm_@p))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@refine (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x7)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@refine))
  :named projection_inverse_FStar.PCM.Mkpcm_@refine))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@0 (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@0))
  :named projection_inverse_FStar.PCM.Mkpcm__@0))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@a (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x1)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@a))
  :named projection_inverse_FStar.PCM.Mkpcm__@a))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@composable (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@composable))
  :named projection_inverse_FStar.PCM.Mkpcm__@composable))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@one (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@one))
  :named projection_inverse_FStar.PCM.Mkpcm__@one))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@op (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@op))
  :named projection_inverse_FStar.PCM.Mkpcm__@op))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(56,2-59,46)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(56,2-56,7)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(56,2-56,7)
           (Valid
            ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(56,2-56,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             @x6))
           ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(56,2-56,7)
           (Valid
            ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(56,2-56,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x7)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
              @x6)))
           ;; def=FStar.PCM.fst(59,7-59,45); use=FStar.PCM.fst(56,2-56,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x7)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
              @x6))
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x7)
               @x5))
             @x6)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(56,2-59,46)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(56,2-59,46)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b))
  :named refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b))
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
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(232,8-232,29); use=PulseCore.Action.fsti(232,8-232,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=PulseCore.Action.fsti(232,12-232,28); use=PulseCore.Action.fsti(232,12-232,28)
      (Valid
       ;; def=PulseCore.Action.fsti(232,12-232,28); use=PulseCore.Action.fsti(232,12-232,28)
       (FStar.PCM.compatible
        (U_succ (U_succ (U_succ U_zero)))
        @x2
        @x3
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x2 @x4)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_288b5263d3f444bbe97f69b0495e7f3f))
  :named refinement_interpretation_Tm_refine_288b5263d3f444bbe97f69b0495e7f3f))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(233,16-234,57); use=PulseCore.Action.fsti(233,16-234,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2938df0be801376734534e8879beb538 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=PulseCore.Action.fsti(233,21-233,37); use=PulseCore.Action.fsti(233,21-233,37)
      (Valid
       ;; def=PulseCore.Action.fsti(233,21-233,37); use=PulseCore.Action.fsti(233,21-233,37)
       (FStar.PCM.compatible (U_succ (U_succ (U_succ U_zero))) @x2 @x3 @x1 @x4))
      ;; def=PulseCore.Action.fsti(234,21-234,55); use=PulseCore.Action.fsti(234,21-234,55)
      (Valid
       ;; def=PulseCore.Action.fsti(234,21-234,55); use=PulseCore.Action.fsti(234,21-234,55)
       (FStar.PCM.frame_compatible (U_succ (U_succ (U_succ U_zero))) @x2 @x3 @x5 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2938df0be801376734534e8879beb538 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2938df0be801376734534e8879beb538))
  :named refinement_interpretation_Tm_refine_2938df0be801376734534e8879beb538))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(64,2-65,27)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(64,2-64,7)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(64,2-64,7)
           (Valid
            ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(64,2-64,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             (FStar.PCM.__proj__Mkpcm___item__one @u2 @x3 @x4)))
           ;; def=FStar.PCM.fst(65,9-65,26); use=FStar.PCM.fst(64,2-64,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             (FStar.PCM.__proj__Mkpcm___item__one @u2 @x3 @x4))
            @x5))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(64,2-65,27)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(64,2-65,27)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935))
  :named refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(54,7-54,23)
      (Valid
       ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(54,7-54,23)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x6))
      ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(55,7-55,32)
      (Valid
       ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(55,7-55,32)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
          @x6))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named refinement_interpretation_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(235,6-235,43); use=PulseCore.Action.fsti(235,6-235,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=PulseCore.Action.fsti(235,11-235,27); use=PulseCore.Action.fsti(235,11-235,27)
      (Valid
       ;; def=PulseCore.Action.fsti(235,11-235,27); use=PulseCore.Action.fsti(235,11-235,27)
       (FStar.PCM.compatible
        (U_succ (U_succ (U_succ U_zero)))
        @x2
        @x3
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x2 @x4)
        @x1))
      ;; def=PulseCore.Action.fsti(235,31-235,41); use=PulseCore.Action.fsti(235,31-235,41)
      (Valid
       ;; def=PulseCore.Action.fsti(235,31-235,41); use=PulseCore.Action.fsti(235,31-235,41)
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ U_zero)))) @x2)
         @x3)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b3be515311eee7f08aff94811f4ec7b1))
  :named refinement_interpretation_Tm_refine_b3be515311eee7f08aff94811f4ec7b1))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
      (Valid
       ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named refinement_interpretation_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(38,4-38,32)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(38,4-38,9)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.PCM.fst(38,4-38,9)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             @x6)
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x6)
             @x5)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(38,4-38,32)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(38,4-38,32)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x3 @u2))
      ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.PCM.fst(24,48-24,78)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x3) (HasType @x5 @x3))
         ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.PCM.fst(24,61-24,77)
         (iff
          ;; def=FStar.PCM.fst(24,61-24,66); use=FStar.PCM.fst(24,61-24,66)
          (Valid
           ;; def=FStar.PCM.fst(24,61-24,66); use=FStar.PCM.fst(24,61-24,66)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          ;; def=FStar.PCM.fst(24,72-24,77); use=FStar.PCM.fst(24,72-24,77)
          (Valid
           ;; def=FStar.PCM.fst(24,72-24,77); use=FStar.PCM.fst(24,72-24,77)
           (ApplyTT (ApplyTT @x1 @x5) @x4))))
        :qid refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
      (Valid
       ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
       (FStar.PCM.composable @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(44,6-44,22)
      (Valid
       ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(44,6-44,22)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x1))
      ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(44,26-44,51)
      (Valid
       ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(44,26-44,51)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x6)
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named refinement_interpretation_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(45,2-47,48)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(45,2-45,7)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(45,2-45,7)
           (Valid
            ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(45,2-45,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             @x6))
           ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(45,2-45,7)
           (Valid
            ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(45,2-45,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
               @x6))
             @x7))
           ;; def=FStar.PCM.fst(47,9-47,47); use=FStar.PCM.fst(45,2-45,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x6)
              @x7))
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
               @x6))
             @x7)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(45,2-47,48)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(45,2-47,48)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_008234c63858379db49cc5ea2545247b))
  :named refinement_kinding_Tm_refine_008234c63858379db49cc5ea2545247b))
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
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(232,8-232,29); use=PulseCore.Action.fsti(232,8-232,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ U_zero)))))
    :pattern
     ((HasType
       (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ U_zero))))))
    :qid refinement_kinding_Tm_refine_288b5263d3f444bbe97f69b0495e7f3f))
  :named refinement_kinding_Tm_refine_288b5263d3f444bbe97f69b0495e7f3f))
; refinement kinding
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(233,16-234,57); use=PulseCore.Action.fsti(233,16-234,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_2938df0be801376734534e8879beb538 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ U_zero)))))
    :pattern
     ((HasType
       (Tm_refine_2938df0be801376734534e8879beb538 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ U_zero))))))
    :qid refinement_kinding_Tm_refine_2938df0be801376734534e8879beb538))
  :named refinement_kinding_Tm_refine_2938df0be801376734534e8879beb538))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b12092c65c1c48799fb8f0642b431935))
  :named refinement_kinding_Tm_refine_b12092c65c1c48799fb8f0642b431935))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named refinement_kinding_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; refinement kinding
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(235,6-235,43); use=PulseCore.Action.fsti(235,6-235,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ U_zero)))))
    :pattern
     ((HasType
       (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ U_zero))))))
    :qid refinement_kinding_Tm_refine_b3be515311eee7f08aff94811f4ec7b1))
  :named refinement_kinding_Tm_refine_b3be515311eee7f08aff94811f4ec7b1))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named refinement_kinding_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named refinement_kinding_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named refinement_kinding_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; subterm ordering
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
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
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.PCM.pcm @u1 @x9))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.PCM.pcm @u1 @x9)))
    :qid subterm_ordering_FStar.PCM.Mkpcm))
  :named subterm_ordering_FStar.PCM.Mkpcm))
; subterm ordering
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6)))
    :qid subterm_ordering_FStar.PCM.Mkpcm_))
  :named subterm_ordering_FStar.PCM.Mkpcm_))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable.1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__op.1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__op))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm___item__op))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
; name-token correspondence
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.PCM.pcm@tok @u0) @x1) (FStar.PCM.pcm @u0 @x1))
    :pattern ((ApplyTT (FStar.PCM.pcm@tok @u0) @x1))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid token_correspondence_FStar.PCM.pcm@tok))
  :named token_correspondence_FStar.PCM.pcm@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.PCM.pcm_@tok @u0) @x1) (FStar.PCM.pcm_ @u0 @x1))
    :pattern ((ApplyTT (FStar.PCM.pcm_@tok @u0) @x1))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid token_correspondence_FStar.PCM.pcm_@tok))
  :named token_correspondence_FStar.PCM.pcm_@tok))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2) (FStar.PCM.symrel @u0 @x1)))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__composable))
  :named typing_FStar.PCM.__proj__Mkpcm___item__composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__one; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(31,2-31,5); use=FStar.PCM.fst(31,2-31,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2) @x1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__one))
  :named typing_FStar.PCM.__proj__Mkpcm___item__one))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
      (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u0 @x2)))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__op))
  :named typing_FStar.PCM.__proj__Mkpcm___item__op))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__p))
  :named typing_FStar.PCM.__proj__Mkpcm__item__p))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
      (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named typing_FStar.PCM.__proj__Mkpcm__item__refine))
; free var typing
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.compatible))
  :named typing_FStar.PCM.compatible))
; free var typing
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.composable))
  :named typing_FStar.PCM.composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (FStar.Ghost.erased @u0 @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x1))
     (HasType (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.PCM.frame_compatible))
  :named typing_FStar.PCM.frame_compatible))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,4-41,15); use=FStar.PCM.fst(41,4-41,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_assoc_l @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_assoc_l @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_assoc_l))
  :named typing_FStar.PCM.lem_assoc_l))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,4-51,15); use=FStar.PCM.fst(51,4-51,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_assoc_r @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_assoc_r @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_assoc_r))
  :named typing_FStar.PCM.lem_assoc_r))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,4-35,19); use=FStar.PCM.fst(35,4-35,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_commutative @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_commutative @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_commutative))
  :named typing_FStar.PCM.lem_commutative))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,4-62,15); use=FStar.PCM.fst(62,4-62,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_is_unit @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_is_unit @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_is_unit))
  :named typing_FStar.PCM.lem_is_unit))
; free var typing
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (HasType (FStar.PCM.op @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.op))
  :named typing_FStar.PCM.op))
; free var typing
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.symrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid typing_FStar.PCM.symrel))
  :named typing_FStar.PCM.symrel))
; free var typing
;;; Fact-ids: Name Prims.l_Exists; Namespace Prims
(assert
 (! ;; def=Prims.fst(477,11-477,19); use=Prims.fst(477,11-477,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
     (HasType (Prims.l_Exists @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.l_Exists @u0 @x1 @x2))
    :qid typing_Prims.l_Exists))
  :named typing_Prims.l_Exists))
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
;;; Fact-ids: Name PulseCore.Action.core_ref; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.core_ref (Tm_type U_zero)) :named typing_PulseCore.Action.core_ref))
; free var typing
;;; Fact-ids: Name PulseCore.Action.ref; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(192,4-192,7); use=PulseCore.Action.fsti(192,4-192,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0)))
     (HasType (PulseCore.Action.ref @x0 @x1) (Tm_type U_zero)))
    :pattern ((PulseCore.Action.ref @x0 @x1))
    :qid typing_PulseCore.Action.ref))
  :named typing_PulseCore.Action.ref))
; typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
  :named typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
; typing_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
(push) ;; push{1
(declare-fun label_1 () Bool)






; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (r: PulseCore.Action.ref a p)
;   (x: FStar.Ghost.erased a)
;   (f:
;   (v: a{FStar.PCM.compatible p x v}
;       -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y})))
;   (v: a{FStar.PCM.compatible p x v /\ p.refine v}).
;   (* - Could not prove post-condition *)
;   FStar.PCM.compatible p x v /\ p.refine v ==> FStar.PCM.compatible p x v
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.Atomic.read’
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
   ;; def=PulseCore.Atomic.fsti(338,0-350,29); use=PulseCore.Atomic.fsti(338,0-350,29)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (PulseCore.Action.ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x0 @x1 @x3))
       (HasType @x5 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3))
       ;; def=PulseCore.Atomic.fsti(346,18-346,34); use=PulseCore.Atomic.fsti(350,26-350,27)
       (Valid
        ;; def=PulseCore.Atomic.fsti(346,18-346,34); use=PulseCore.Atomic.fsti(350,26-350,27)
        (FStar.PCM.compatible
         (U_succ (U_succ (U_succ U_zero)))
         @x0
         @x1
         (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
         @x5))
       ;; def=PulseCore.Atomic.fsti(346,38-346,48); use=PulseCore.Atomic.fsti(350,26-350,27)
       (Valid
        ;; def=PulseCore.Atomic.fsti(346,38-346,48); use=PulseCore.Atomic.fsti(350,26-350,27)
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ U_zero)))) @x0)
          @x1)
         @x5)))
      ;; def=PulseCore.Atomic.fsti(343,12-343,28); use=PulseCore.Atomic.fsti(350,26-350,27)
      (or
       label_1
       ;; def=PulseCore.Atomic.fsti(343,12-343,28); use=PulseCore.Atomic.fsti(350,26-350,27)
       (Valid
        ;; def=PulseCore.Atomic.fsti(343,12-343,28); use=PulseCore.Atomic.fsti(350,26-350,27)
        (FStar.PCM.compatible
         (U_succ (U_succ (U_succ U_zero)))
         @x0
         @x1
         (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
         @x5))))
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

; QUERY ID: (PulseCore.Atomic.read, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b (Term Term Term) Term)
; haseq for Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b
;;; Fact-ids: Name PulseCore.Action.share; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(258,4-258,51); use=PulseCore.Action.fsti(258,4-258,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ U_zero)))
        (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x2))))
    :qid haseqTm_refine_12f36f9cb6f99d9bceae705f6fc62a1b))
  :named haseqTm_refine_12f36f9cb6f99d9bceae705f6fc62a1b))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Action.share; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(258,4-258,51); use=PulseCore.Action.fsti(258,4-258,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x2))
      ;; def=PulseCore.Action.fsti(258,29-258,49); use=PulseCore.Action.fsti(258,29-258,49)
      (Valid
       ;; def=PulseCore.Action.fsti(258,29-258,49); use=PulseCore.Action.fsti(258,29-258,49)
       (FStar.PCM.composable
        (U_succ (U_succ (U_succ U_zero)))
        @x2
        @x3
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x2 @x4)
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x2 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b))
  :named refinement_interpretation_Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b))
; refinement kinding
;;; Fact-ids: Name PulseCore.Action.share; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(258,4-258,51); use=PulseCore.Action.fsti(258,4-258,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ U_zero)))))
    :pattern
     ((HasType
       (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ U_zero))))))
    :qid refinement_kinding_Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b))
  :named refinement_kinding_Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: PulseCore.Action.ref a pcm)
;   (v0: FStar.Ghost.erased a)
;   (v1: FStar.Ghost.erased a {FStar.PCM.composable pcm v0 v1})
;   (any_result: a).
;   v0 == any_result ==> (forall (any_result: a). v1 == any_result ==> FStar.PCM.composable pcm v0 v1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.Atomic.share’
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
   ;; def=PulseCore.Atomic.fsti(364,0-373,41); use=PulseCore.Atomic.fsti(364,0-373,41)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (PulseCore.Action.ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x3))
       (HasType @x5 @x0)
       ;; def=FStar.PCM.fst(85,33-85,34); use=PulseCore.Atomic.fsti(365,8-373,41)
       (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3) @x5))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fsti(365,8-373,41)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x0)
          ;; def=FStar.PCM.fst(85,38-85,61); use=PulseCore.Atomic.fsti(372,19-372,29)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4) @x6))
         ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fsti(372,27-372,29)
         (or
          label_1
          ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fsti(372,27-372,29)
          (Valid
           ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fsti(372,27-372,29)
           (FStar.PCM.composable
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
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

; QUERY ID: (PulseCore.Atomic.share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: PulseCore.Action.ref a pcm)
;   (v0: FStar.Ghost.erased a)
;   (v1: FStar.Ghost.erased a {FStar.PCM.composable pcm v0 v1}).
;   (* - Could not prove post-condition *)
;   forall (any_result: a).
;     v0 == any_result ==>
;     (forall (any_result: a). v1 == any_result ==> FStar.PCM.composable pcm v0 v1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let share’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (PulseCore.Action.ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x3)))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(295,28-295,64)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 @x0)
          ;; def=FStar.PCM.fst(85,33-85,34); use=PulseCore.Atomic.fst(295,28-295,64)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3) @x5))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(295,28-295,64)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 @x0)
             ;; def=FStar.PCM.fst(85,38-85,61); use=PulseCore.Atomic.fst(295,28-295,64)
             (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4) @x6))
            ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fst(295,50-295,55)
            (or
             label_1
             ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fst(295,50-295,55)
             (Valid
              ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fst(295,50-295,55)
              (FStar.PCM.composable
               (U_succ (U_succ (U_succ U_zero)))
               @x0
               @x1
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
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

; QUERY ID: (PulseCore.Atomic.share, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: PulseCore.Action.ref a pcm)
;   (v0: FStar.Ghost.erased a)
;   (v1: FStar.Ghost.erased a)
;   (_: Prims.squash (FStar.PCM.composable pcm v0 v1)).
;   (* - Could not prove post-condition *)
;   forall (any_result: a).
;     v0 == any_result ==>
;     (forall (any_result: a). v1 == any_result ==> FStar.PCM.composable pcm v0 v1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.Atomic.gather’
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
   ;; def=PulseCore.Atomic.fsti(375,0-384,38); use=PulseCore.Atomic.fsti(375,0-384,38)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (PulseCore.Action.ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType
        @x5
        (Prims.squash
         (FStar.PCM.composable
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          @x1
          (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
          (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fsti(384,14-384,37)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x0)
          ;; def=FStar.PCM.fst(85,33-85,34); use=PulseCore.Atomic.fsti(384,14-384,37)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3) @x6))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fsti(384,14-384,37)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 @x0)
             ;; def=FStar.PCM.fst(85,38-85,61); use=PulseCore.Atomic.fsti(384,24-384,36)
             (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4) @x7))
            ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fsti(384,34-384,36)
            (or
             label_1
             ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fsti(384,34-384,36)
             (Valid
              ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fsti(384,34-384,36)
              (FStar.PCM.composable
               (U_succ (U_succ (U_succ U_zero)))
               @x0
               @x1
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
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

; QUERY ID: (PulseCore.Atomic.gather, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: PulseCore.Action.ref a pcm)
;   (v0: FStar.Ghost.erased a)
;   (v1: FStar.Ghost.erased a).
;   (* - Could not prove post-condition *)
;   forall (_: Prims.squash (FStar.PCM.composable pcm v0 v1)).
;     (* - Could not prove post-condition *)
;     forall (any_result: a).
;       v0 == any_result ==>
;       (forall (any_result: a). v1 == any_result ==> FStar.PCM.composable pcm v0 v1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let gather’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (PulseCore.Action.ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0)))
      ;; def=PulseCore.Atomic.fst(296,29-296,66); use=PulseCore.Atomic.fst(296,29-296,66)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (Prims.squash
           (FStar.PCM.composable
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4))))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(296,51-296,57)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 @x0)
             ;; def=FStar.PCM.fst(85,33-85,34); use=PulseCore.Atomic.fst(296,51-296,57)
             (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3) @x6))
            ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(296,51-296,57)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 @x0)
                ;; def=FStar.PCM.fst(85,38-85,61); use=PulseCore.Atomic.fst(296,51-296,57)
                (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4) @x7))
               ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fst(296,51-296,57)
               (or
                label_1
                ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fst(296,51-296,57)
                (Valid
                 ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fst(296,51-296,57)
                 (FStar.PCM.composable
                  (U_succ (U_succ (U_succ U_zero)))
                  @x0
                  @x1
                  (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
                  (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
              :qid @query.3)))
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

; QUERY ID: (PulseCore.Atomic.gather, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Action.core_ghost_ref () Term)
(declare-fun PulseCore.Action.ghost_ref (Term Term) Term)
; Equation for PulseCore.Action.ghost_ref
;;; Fact-ids: Name PulseCore.Action.ghost_ref; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(313,4-313,13); use=PulseCore.Action.fsti(313,4-313,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.Action.ghost_ref @x0 @x1) PulseCore.Action.core_ghost_ref)
    :pattern ((PulseCore.Action.ghost_ref @x0 @x1))
    :qid equation_PulseCore.Action.ghost_ref))
  :named equation_PulseCore.Action.ghost_ref))
; function token typing
;;; Fact-ids: Name PulseCore.Action.core_ghost_ref; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.core_ghost_ref (Tm_type U_zero))
  :named function_token_typing_PulseCore.Action.core_ghost_ref))
; free var typing
;;; Fact-ids: Name PulseCore.Action.core_ghost_ref; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.core_ghost_ref (Tm_type U_zero))
  :named typing_PulseCore.Action.core_ghost_ref))
; free var typing
;;; Fact-ids: Name PulseCore.Action.ghost_ref; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(313,4-313,13); use=PulseCore.Action.fsti(313,4-313,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0)))
     (HasType (PulseCore.Action.ghost_ref @x0 @x1) (Tm_type U_zero)))
    :pattern ((PulseCore.Action.ghost_ref @x0 @x1))
    :qid typing_PulseCore.Action.ghost_ref))
  :named typing_PulseCore.Action.ghost_ref))
(push) ;; push{1
(declare-fun label_1 () Bool)
















; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (r: PulseCore.Action.ghost_ref p)
;   (x: FStar.Ghost.erased a)
;   (f:
;   (v: a{FStar.PCM.compatible p x v}
;       -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y})))
;   (v: FStar.Ghost.erased (v: a{FStar.PCM.compatible p x v /\ p.refine v})).
;   (* - Could not prove post-condition *)
;   forall (any_result: v: a{FStar.PCM.compatible p x v /\ p.refine v}).
;     v == any_result ==> FStar.PCM.compatible p x v /\ p.refine v ==> FStar.PCM.compatible p x v
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.Atomic.ghost_read’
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
   ;; def=PulseCore.Atomic.fsti(408,0-419,35); use=PulseCore.Atomic.fsti(408,0-419,35)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (PulseCore.Action.ghost_ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x0 @x1 @x3))
       (HasType
        @x5
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ U_zero)))
         (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3))))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fsti(419,14-419,34)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3))
          ;; def=PulseCore.Atomic.fsti(413,8-419,10); use=PulseCore.Atomic.fsti(419,30-419,33)
          (=
           (FStar.Ghost.reveal
            (U_succ (U_succ (U_succ U_zero)))
            (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
            @x5)
           @x6)
          ;; def=PulseCore.Atomic.fsti(416,25-416,41); use=PulseCore.Atomic.fsti(419,32-419,33)
          (Valid
           ;; def=PulseCore.Atomic.fsti(416,25-416,41); use=PulseCore.Atomic.fsti(419,32-419,33)
           (FStar.PCM.compatible
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
            (FStar.Ghost.reveal
             (U_succ (U_succ (U_succ U_zero)))
             (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
             @x5)))
          ;; def=PulseCore.Atomic.fsti(416,45-416,55); use=PulseCore.Atomic.fsti(419,32-419,33)
          (Valid
           ;; def=PulseCore.Atomic.fsti(416,45-416,55); use=PulseCore.Atomic.fsti(419,32-419,33)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ U_zero))))
              @x0)
             @x1)
            (FStar.Ghost.reveal
             (U_succ (U_succ (U_succ U_zero)))
             (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
             @x5))))
         ;; def=PulseCore.Atomic.fsti(413,12-413,28); use=PulseCore.Atomic.fsti(419,32-419,33)
         (or
          label_1
          ;; def=PulseCore.Atomic.fsti(413,12-413,28); use=PulseCore.Atomic.fsti(419,32-419,33)
          (Valid
           ;; def=PulseCore.Atomic.fsti(413,12-413,28); use=PulseCore.Atomic.fsti(419,32-419,33)
           (FStar.PCM.compatible
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
            (FStar.Ghost.reveal
             (U_succ (U_succ (U_succ U_zero)))
             (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
             @x5)))))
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

; QUERY ID: (PulseCore.Atomic.ghost_read, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





























; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (r: PulseCore.Action.ghost_ref p)
;   (x: FStar.Ghost.erased a)
;   (f:
;   (v: a{FStar.PCM.compatible p x v}
;       -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y}))).
;   (forall (v: FStar.Ghost.erased (v: a{FStar.PCM.compatible p x v /\ p.refine v})).
;       (* - Could not prove post-condition *)
;       forall (any_result: v: a{FStar.PCM.compatible p x v /\ p.refine v}).
;         v == any_result ==> FStar.PCM.compatible p x v /\ p.refine v ==> FStar.PCM.compatible p x v) /\
;   (forall (v: FStar.Ghost.erased (v: a{FStar.PCM.compatible p x v /\ p.refine v})).
;       (* - Could not prove post-condition *)
;       forall (any_result: v: a{FStar.PCM.compatible p x v /\ p.refine v}).
;         v == any_result ==> FStar.PCM.compatible p x v /\ p.refine v ==> FStar.PCM.compatible p x v)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ghost_read’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (PulseCore.Action.ghost_ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x0 @x1 @x3)))
      ;; def=PulseCore.Atomic.fst(312,2-312,42); use=PulseCore.Atomic.fst(312,2-312,42)
      (and
       ;; def=PulseCore.Atomic.fst(312,2-312,42); use=PulseCore.Atomic.fst(312,2-312,42)
       (forall ((@x5 Term))
        (! (implies
          (HasType
           @x5
           (FStar.Ghost.erased
            (U_succ (U_succ (U_succ U_zero)))
            (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(312,2-312,42)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3))
              ;; def=PulseCore.Atomic.fst(305,8-311,10); use=PulseCore.Atomic.fst(312,2-312,42)
              (=
               (FStar.Ghost.reveal
                (U_succ (U_succ (U_succ U_zero)))
                (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
                @x5)
               @x6)
              ;; def=PulseCore.Atomic.fst(308,25-308,41); use=PulseCore.Atomic.fst(312,2-312,42)
              (Valid
               ;; def=PulseCore.Atomic.fst(308,25-308,41); use=PulseCore.Atomic.fst(312,2-312,42)
               (FStar.PCM.compatible
                (U_succ (U_succ (U_succ U_zero)))
                @x0
                @x1
                (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
                (FStar.Ghost.reveal
                 (U_succ (U_succ (U_succ U_zero)))
                 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
                 @x5)))
              ;; def=PulseCore.Atomic.fst(308,45-308,55); use=PulseCore.Atomic.fst(312,2-312,42)
              (Valid
               ;; def=PulseCore.Atomic.fst(308,45-308,55); use=PulseCore.Atomic.fst(312,2-312,42)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ U_zero))))
                  @x0)
                 @x1)
                (FStar.Ghost.reveal
                 (U_succ (U_succ (U_succ U_zero)))
                 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
                 @x5))))
             ;; def=PulseCore.Atomic.fst(305,12-305,28); use=PulseCore.Atomic.fst(311,32-311,33)
             (or
              label_1
              ;; def=PulseCore.Atomic.fst(305,12-305,28); use=PulseCore.Atomic.fst(312,2-312,42)
              (Valid
               ;; def=PulseCore.Atomic.fst(305,12-305,28); use=PulseCore.Atomic.fst(312,2-312,42)
               (FStar.PCM.compatible
                (U_succ (U_succ (U_succ U_zero)))
                @x0
                @x1
                (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
                (FStar.Ghost.reveal
                 (U_succ (U_succ (U_succ U_zero)))
                 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
                 @x5)))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=PulseCore.Atomic.fst(312,2-312,42); use=PulseCore.Atomic.fst(312,2-312,42)
       (forall ((@x5 Term))
        (! (implies
          (HasType
           @x5
           (FStar.Ghost.erased
            (U_succ (U_succ (U_succ U_zero)))
            (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(312,26-312,36)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3))
              ;; def=PulseCore.Atomic.fst(305,8-305,29); use=PulseCore.Atomic.fst(312,26-312,36)
              (=
               (FStar.Ghost.reveal
                (U_succ (U_succ (U_succ U_zero)))
                (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
                @x5)
               @x6)
              ;; def=PulseCore.Action.fsti(348,19-348,35); use=PulseCore.Atomic.fst(312,26-312,36)
              (Valid
               ;; def=PulseCore.Action.fsti(348,19-348,35); use=PulseCore.Atomic.fst(312,26-312,36)
               (FStar.PCM.compatible
                (U_succ (U_succ (U_succ U_zero)))
                @x0
                @x1
                (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
                (FStar.Ghost.reveal
                 (U_succ (U_succ (U_succ U_zero)))
                 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
                 @x5)))
              ;; def=PulseCore.Action.fsti(348,39-348,49); use=PulseCore.Atomic.fst(312,26-312,36)
              (Valid
               ;; def=PulseCore.Action.fsti(348,39-348,49); use=PulseCore.Atomic.fst(312,26-312,36)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ U_zero))))
                  @x0)
                 @x1)
                (FStar.Ghost.reveal
                 (U_succ (U_succ (U_succ U_zero)))
                 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
                 @x5))))
             ;; def=PulseCore.Atomic.fst(305,12-305,28); use=PulseCore.Atomic.fst(312,26-312,36)
             (or
              label_2
              ;; def=PulseCore.Atomic.fst(305,12-305,28); use=PulseCore.Atomic.fst(312,26-312,36)
              (Valid
               ;; def=PulseCore.Atomic.fst(305,12-305,28); use=PulseCore.Atomic.fst(312,26-312,36)
               (FStar.PCM.compatible
                (U_succ (U_succ (U_succ U_zero)))
                @x0
                @x1
                (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
                (FStar.Ghost.reveal
                 (U_succ (U_succ (U_succ U_zero)))
                 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
                 @x5)))))
            :qid @query.4)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Atomic.ghost_read, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: PulseCore.Action.ghost_ref pcm)
;   (v0: FStar.Ghost.erased a)
;   (v1: FStar.Ghost.erased a {FStar.PCM.composable pcm v0 v1})
;   (any_result: a).
;   v0 == any_result ==> (forall (any_result: a). v1 == any_result ==> FStar.PCM.composable pcm v0 v1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.Atomic.ghost_share’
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
   ;; def=PulseCore.Atomic.fsti(432,0-441,53); use=PulseCore.Atomic.fsti(432,0-441,53)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (PulseCore.Action.ghost_ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x3))
       (HasType @x5 @x0)
       ;; def=FStar.PCM.fst(85,33-85,34); use=PulseCore.Atomic.fsti(433,8-441,53)
       (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3) @x5))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fsti(433,8-441,53)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x0)
          ;; def=FStar.PCM.fst(85,38-85,61); use=PulseCore.Atomic.fsti(440,25-440,35)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4) @x6))
         ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fsti(440,33-440,35)
         (or
          label_1
          ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fsti(440,33-440,35)
          (Valid
           ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fsti(440,33-440,35)
           (FStar.PCM.composable
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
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

; QUERY ID: (PulseCore.Atomic.ghost_share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: PulseCore.Action.ghost_ref pcm)
;   (v0: FStar.Ghost.erased a)
;   (v1: FStar.Ghost.erased a {FStar.PCM.composable pcm v0 v1}).
;   (* - Could not prove post-condition *)
;   forall (any_result: a).
;     v0 == any_result ==>
;     (forall (any_result: a). v1 == any_result ==> FStar.PCM.composable pcm v0 v1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ghost_share’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (PulseCore.Action.ghost_ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x3)))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(315,26-315,68)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 @x0)
          ;; def=FStar.PCM.fst(85,33-85,34); use=PulseCore.Atomic.fst(315,26-315,68)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3) @x5))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(315,26-315,68)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 @x0)
             ;; def=FStar.PCM.fst(85,38-85,61); use=PulseCore.Atomic.fst(315,26-315,68)
             (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4) @x6))
            ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fst(315,48-315,59)
            (or
             label_1
             ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fst(315,48-315,59)
             (Valid
              ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fst(315,48-315,59)
              (FStar.PCM.composable
               (U_succ (U_succ (U_succ U_zero)))
               @x0
               @x1
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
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

; QUERY ID: (PulseCore.Atomic.ghost_share, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: PulseCore.Action.ghost_ref pcm)
;   (v0: FStar.Ghost.erased a)
;   (v1: FStar.Ghost.erased a)
;   (_: Prims.squash (FStar.PCM.composable pcm v0 v1)).
;   (* - Could not prove post-condition *)
;   forall (any_result: a).
;     v0 == any_result ==>
;     (forall (any_result: a). v1 == any_result ==> FStar.PCM.composable pcm v0 v1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.Atomic.ghost_gather’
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
   ;; def=PulseCore.Atomic.fsti(443,0-452,44); use=PulseCore.Atomic.fsti(443,0-452,44)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (PulseCore.Action.ghost_ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType
        @x5
        (Prims.squash
         (FStar.PCM.composable
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          @x1
          (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
          (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fsti(452,14-452,43)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x0)
          ;; def=FStar.PCM.fst(85,33-85,34); use=PulseCore.Atomic.fsti(452,14-452,43)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3) @x6))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fsti(452,14-452,43)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 @x0)
             ;; def=FStar.PCM.fst(85,38-85,61); use=PulseCore.Atomic.fsti(452,30-452,42)
             (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4) @x7))
            ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fsti(452,40-452,42)
            (or
             label_1
             ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fsti(452,40-452,42)
             (Valid
              ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fsti(452,40-452,42)
              (FStar.PCM.composable
               (U_succ (U_succ (U_succ U_zero)))
               @x0
               @x1
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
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

; QUERY ID: (PulseCore.Atomic.ghost_gather, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: PulseCore.Action.ghost_ref pcm)
;   (v0: FStar.Ghost.erased a)
;   (v1: FStar.Ghost.erased a).
;   (* - Could not prove post-condition *)
;   forall (_: Prims.squash (FStar.PCM.composable pcm v0 v1)).
;     (* - Could not prove post-condition *)
;     forall (any_result: a).
;       v0 == any_result ==>
;       (forall (any_result: a). v1 == any_result ==> FStar.PCM.composable pcm v0 v1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ghost_gather’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (PulseCore.Action.ghost_ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0)))
      ;; def=PulseCore.Atomic.fst(316,27-316,70); use=PulseCore.Atomic.fst(316,27-316,70)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (Prims.squash
           (FStar.PCM.composable
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4))))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(316,49-316,61)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 @x0)
             ;; def=FStar.PCM.fst(85,33-85,34); use=PulseCore.Atomic.fst(316,49-316,61)
             (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3) @x6))
            ;; def=Prims.fst(419,66-419,102); use=PulseCore.Atomic.fst(316,49-316,61)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 @x0)
                ;; def=FStar.PCM.fst(85,38-85,61); use=PulseCore.Atomic.fst(316,49-316,61)
                (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4) @x7))
               ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fst(316,49-316,61)
               (or
                label_1
                ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fst(316,49-316,61)
                (Valid
                 ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Atomic.fst(316,49-316,61)
                 (FStar.PCM.composable
                  (U_succ (U_succ (U_succ U_zero)))
                  @x0
                  @x1
                  (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
                  (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
              :qid @query.3)))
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

; QUERY ID: (PulseCore.Atomic.ghost_gather, 2)
; STATUS: unsat
