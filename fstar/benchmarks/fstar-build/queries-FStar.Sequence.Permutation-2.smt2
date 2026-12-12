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
(declare-fun FStar.Algebra.CommMonoid.CM (Universe Term Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@a (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@associativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@commutativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@identity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@mult (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@unit (Term) Term)
(declare-fun FStar.Algebra.CommMonoid.__proj__CM__item__mult (Universe Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok (Universe) Term)
(declare-fun FStar.Algebra.CommMonoid.__proj__CM__item__unit (Universe Term Term) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.cm (Universe Term) Term)
; token
(declare-fun FStar.Algebra.CommMonoid.cm@tok (Universe) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; x: a -> y: a -> z: a -> FStar.Pervasives.Lemma (ensures mult (mult x y) z == mult x (mult y z))
(declare-fun Tm_arrow_4b7637988285e4cbb50328f96f18a508 (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures mult unit x == x)
(declare-fun Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 (Term Universe Term Term) Term)
; x: a -> y: a -> FStar.Pervasives.Lemma (ensures mult x y == mult y x)
(declare-fun Tm_arrow_c20a94fb2760b092732ae92fea745def (Term Universe Term) Term)
; _: a -> _: a -> a
(declare-fun Tm_arrow_d64d4275ed8e577d65d5c1671754751b (Term Universe) Term)
; projectee: cm a -> _: a -> _: a -> a
(declare-fun Tm_arrow_e33a6a9514db6f75aaa390f8c4222966 (Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_be4af639e032fcbb412191e58f56a5c8 (Universe Term Term Term) Term)
(declare-fun Tm_refine_d348069c97a05bf0255ba9f6faec1321 (Universe Term Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Algebra.CommMonoid.CM ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 119)
  (=
   __@x0
   (FStar.Algebra.CommMonoid.CM
    (FStar.Algebra.CommMonoid.CM_@0 __@x0)
    (FStar.Algebra.CommMonoid.CM_@a __@x0)
    (FStar.Algebra.CommMonoid.CM_@unit __@x0)
    (FStar.Algebra.CommMonoid.CM_@mult __@x0)
    (FStar.Algebra.CommMonoid.CM_@identity __@x0)
    (FStar.Algebra.CommMonoid.CM_@associativity __@x0)
    (FStar.Algebra.CommMonoid.CM_@commutativity __@x0)))))
; interpretation_Tm_arrow_4b7637988285e4cbb50328f96f18a508
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-26,74); use=FStar.Algebra.CommMonoid.fst(25,23-26,74)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x1 @u2 @x3))
     (and
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-26,74); use=FStar.Algebra.CommMonoid.fst(25,23-26,74)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1) (HasType @x6 @x1))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u2 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_4b7637988285e4cbb50328f96f18a508.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-26,74); use=FStar.Algebra.CommMonoid.fst(25,23-26,74)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_4b7637988285e4cbb50328f96f18a508.2))
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-26,74); use=FStar.Algebra.CommMonoid.fst(25,23-26,74)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_4b7637988285e4cbb50328f96f18a508.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x1 @u2 @x3)))
    :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_4b7637988285e4cbb50328f96f18a508))
  :named FStar.Algebra.CommMonoid_interpretation_Tm_arrow_4b7637988285e4cbb50328f96f18a508))
; interpretation_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-24,49); use=FStar.Algebra.CommMonoid.fst(24,18-24,49)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-24,49); use=FStar.Algebra.CommMonoid.fst(24,18-24,49)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u2 @x3 @x4 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x1 @u2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033))
  :named FStar.Algebra.CommMonoid_interpretation_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033))
; interpretation_Tm_arrow_c20a94fb2760b092732ae92fea745def
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-27,65); use=FStar.Algebra.CommMonoid.fst(27,21-27,65)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c20a94fb2760b092732ae92fea745def @x1 @u2 @x3))
     (and
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-27,65); use=FStar.Algebra.CommMonoid.fst(27,21-27,65)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u2 @x3 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_c20a94fb2760b092732ae92fea745def.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-27,65); use=FStar.Algebra.CommMonoid.fst(27,21-27,65)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_c20a94fb2760b092732ae92fea745def.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c20a94fb2760b092732ae92fea745def @x1 @u2 @x3)))
    :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_c20a94fb2760b092732ae92fea745def))
  :named FStar.Algebra.CommMonoid_interpretation_Tm_arrow_c20a94fb2760b092732ae92fea745def))
; interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-20,10); use=FStar.Algebra.CommMonoid.fst(23,10-23,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2))
     (and
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-20,10); use=FStar.Algebra.CommMonoid.fst(23,10-23,21)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-20,10); use=FStar.Algebra.CommMonoid.fst(23,10-23,21)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2)))
    :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named FStar.Algebra.CommMonoid_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; interpretation_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-21,6); use=FStar.Algebra.CommMonoid.fst(20,9-21,6)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e33a6a9514db6f75aaa390f8c4222966 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-21,6); use=FStar.Algebra.CommMonoid.fst(20,9-21,6)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Algebra.CommMonoid.cm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-21,6); use=FStar.Algebra.CommMonoid.fst(20,9-21,6)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e33a6a9514db6f75aaa390f8c4222966 @u1)))
    :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966))
  :named FStar.Algebra.CommMonoid_interpretation_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966))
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
; Assumption: FStar.Algebra.CommMonoid.cm__uu___haseq
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm__uu___haseq; Namespace FStar.Algebra.CommMonoid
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
            (HasType @x4 (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x1 @u0 @x3 @x2))
            (HasType @x5 (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x1 @u0 @x3))
            (HasType @x6 (Tm_arrow_c20a94fb2760b092732ae92fea745def @x1 @u0 @x3)))
           (and
            (Valid (Prims.hasEq @u0 @x1))
            (Valid (Prims.hasEq @u0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x1 @u0 @x3 @x2)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x1 @u0 @x3)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_c20a94fb2760b092732ae92fea745def @x1 @u0 @x3)))))
          :qid assumption_FStar.Algebra.CommMonoid.cm__uu___haseq.2)))
       (Valid (Prims.hasEq @u0 (FStar.Algebra.CommMonoid.cm @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Algebra.CommMonoid.cm @u0 @x1)))
      :qid assumption_FStar.Algebra.CommMonoid.cm__uu___haseq.1))
    :qid assumption_FStar.Algebra.CommMonoid.cm__uu___haseq))
  :named assumption_FStar.Algebra.CommMonoid.cm__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= 119 (Term_constr_id (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.CM))
  :named constructor_distinct_FStar.Algebra.CommMonoid.CM))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,5-20,7); use=FStar.Algebra.CommMonoid.fst(20,5-20,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Algebra.CommMonoid.cm @u0 @x1)))
    :pattern ((FStar.Algebra.CommMonoid.cm @u0 @x1))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.cm))
  :named constructor_distinct_FStar.Algebra.CommMonoid.cm))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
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
      (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Algebra.CommMonoid.cm @u1 @x8))
     (and
      (HasTypeFuel @u0 @x8 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x8)
      (HasTypeFuel @u0 @x4 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x8 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x8 @u1 @x4 @x3))
      (HasTypeFuel @u0 @x6 (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x8 @u1 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_c20a94fb2760b092732ae92fea745def @x8 @u1 @x4))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (FStar.Algebra.CommMonoid.cm @u1 @x8)))
    :qid data_elim_FStar.Algebra.CommMonoid.CM))
  :named data_elim_FStar.Algebra.CommMonoid.CM))
; data constructor typing intro
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x2 @u1 @x4 @x3))
      (HasTypeFuel @u0 @x6 (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x2 @u1 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_c20a94fb2760b092732ae92fea745def @x2 @u1 @x4)))
     (HasTypeFuel
      @u0
      (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Algebra.CommMonoid.cm @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (FStar.Algebra.CommMonoid.cm @u1 @x2)))
    :qid data_typing_intro_FStar.Algebra.CommMonoid.CM@tok))
  :named data_typing_intro_FStar.Algebra.CommMonoid.CM@tok))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Algebra.CommMonoid.cm@tok @u0)))
    :pattern ((FStar.Algebra.CommMonoid.cm@tok @u0))
    :qid fresh_token_FStar.Algebra.CommMonoid.cm@tok))
  :named fresh_token_FStar.Algebra.CommMonoid.cm@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,5-20,7); use=FStar.Algebra.CommMonoid.fst(20,5-20,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.cm @u2 @x3))
     (and
      (is-FStar.Algebra.CommMonoid.CM @x1)
      (= @u2 (FStar.Algebra.CommMonoid.CM_@0 @x1))
      (= @x3 (FStar.Algebra.CommMonoid.CM_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.cm @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Algebra.CommMonoid.cm))
  :named fuel_guarded_inversion_FStar.Algebra.CommMonoid.cm))
; function token typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(23,4-23,8); use=FStar.Algebra.CommMonoid.fst(23,4-23,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u0)
     (Tm_arrow_e33a6a9514db6f75aaa390f8c4222966 @u0))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u0))
    :qid function_token_typing_FStar.Algebra.CommMonoid.__proj__CM__item__mult))
  :named function_token_typing_FStar.Algebra.CommMonoid.__proj__CM__item__mult))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_0f4d2fc391b386a484bd7ea17e292db4
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(26,22-26,74); use=FStar.Algebra.CommMonoid.fst(26,22-26,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_0f4d2fc391b386a484bd7ea17e292db4))
  :named haseqTm_refine_0f4d2fc391b386a484bd7ea17e292db4))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_be4af639e032fcbb412191e58f56a5c8
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(24,23-24,49); use=FStar.Algebra.CommMonoid.fst(24,23-24,49)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_be4af639e032fcbb412191e58f56a5c8))
  :named haseqTm_refine_be4af639e032fcbb412191e58f56a5c8))
; haseq for Tm_refine_d348069c97a05bf0255ba9f6faec1321
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(27,33-27,65); use=FStar.Algebra.CommMonoid.fst(27,33-27,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_d348069c97a05bf0255ba9f6faec1321))
  :named haseqTm_refine_d348069c97a05bf0255ba9f6faec1321))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! (and
   ;; def=FStar.Algebra.CommMonoid.fst(20,5-20,7); use=FStar.Algebra.CommMonoid.fst(20,5-20,7)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Algebra.CommMonoid.cm@tok @u0))
     :pattern ((FStar.Algebra.CommMonoid.cm@tok @u0))
     :qid kinding_FStar.Algebra.CommMonoid.cm@tok))
   ;; def=FStar.Algebra.CommMonoid.fst(20,5-20,7); use=FStar.Algebra.CommMonoid.fst(20,5-20,7)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Algebra.CommMonoid.cm @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Algebra.CommMonoid.cm @u0 @x1))
     :qid kinding_FStar.Algebra.CommMonoid.cm@tok.1)))
  :named kinding_FStar.Algebra.CommMonoid.cm@tok))
; kinding_Tm_arrow_4b7637988285e4cbb50328f96f18a508
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-26,74); use=FStar.Algebra.CommMonoid.fst(25,23-26,74)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_4b7637988285e4cbb50328f96f18a508))
  :named kinding_Tm_arrow_4b7637988285e4cbb50328f96f18a508))
; kinding_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-24,49); use=FStar.Algebra.CommMonoid.fst(24,18-24,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033))
  :named kinding_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033))
; kinding_Tm_arrow_c20a94fb2760b092732ae92fea745def
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-27,65); use=FStar.Algebra.CommMonoid.fst(27,21-27,65)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_c20a94fb2760b092732ae92fea745def @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_c20a94fb2760b092732ae92fea745def @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_c20a94fb2760b092732ae92fea745def))
  :named kinding_Tm_arrow_c20a94fb2760b092732ae92fea745def))
; kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-20,10); use=FStar.Algebra.CommMonoid.fst(23,10-23,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; kinding_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-21,6); use=FStar.Algebra.CommMonoid.fst(20,9-21,6)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e33a6a9514db6f75aaa390f8c4222966 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_e33a6a9514db6f75aaa390f8c4222966 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966))
  :named kinding_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(23,4-23,8); use=FStar.Algebra.CommMonoid.fst(23,4-23,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2)
     (FStar.Algebra.CommMonoid.CM_@mult @x2))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2))
    :qid proj_equation_FStar.Algebra.CommMonoid.CM_@mult))
  :named proj_equation_FStar.Algebra.CommMonoid.CM_@mult))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(22,4-22,8); use=FStar.Algebra.CommMonoid.fst(22,4-22,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.__proj__CM__item__unit @u0 @x1 @x2)
     (FStar.Algebra.CommMonoid.CM_@unit @x2))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__unit @u0 @x1 @x2))
    :qid proj_equation_FStar.Algebra.CommMonoid.CM_@unit))
  :named proj_equation_FStar.Algebra.CommMonoid.CM_@unit))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@0 (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @u0)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@0))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@a (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x1)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@a))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@associativity
      (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x5)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@associativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@associativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@commutativity
      (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x6)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@commutativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@commutativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@identity
      (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x4)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@identity))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@identity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@mult (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x3)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@mult))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@mult))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@unit (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x2)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@unit))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@unit))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(26,22-26,74); use=FStar.Algebra.CommMonoid.fst(26,22-26,74)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.fst(26,22-26,74)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.fst(26,22-26,27)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.fst(26,28-26,74); use=FStar.Algebra.CommMonoid.fst(26,22-26,27)
           (=
            (ApplyTT (ApplyTT @x3 (ApplyTT (ApplyTT @x3 @x4) @x5)) @x6)
            (ApplyTT (ApplyTT @x3 @x4) (ApplyTT (ApplyTT @x3 @x5) @x6))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.fst(26,22-26,74)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.fst(26,22-26,74)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_0f4d2fc391b386a484bd7ea17e292db4.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_0f4d2fc391b386a484bd7ea17e292db4))
  :named refinement_interpretation_Tm_refine_0f4d2fc391b386a484bd7ea17e292db4))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(24,23-24,49); use=FStar.Algebra.CommMonoid.fst(24,23-24,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.fst(24,23-24,49)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.fst(24,23-24,28)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.fst(24,29-24,49); use=FStar.Algebra.CommMonoid.fst(24,23-24,28)
           (= (ApplyTT (ApplyTT @x3 @x4) @x5) @x5))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.fst(24,23-24,49)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.fst(24,23-24,49)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_be4af639e032fcbb412191e58f56a5c8.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_be4af639e032fcbb412191e58f56a5c8))
  :named refinement_interpretation_Tm_refine_be4af639e032fcbb412191e58f56a5c8))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(27,33-27,65); use=FStar.Algebra.CommMonoid.fst(27,33-27,65)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.fst(27,33-27,65)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.fst(27,33-27,38)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.fst(27,39-27,65); use=FStar.Algebra.CommMonoid.fst(27,33-27,38)
           (= (ApplyTT (ApplyTT @x3 @x4) @x5) (ApplyTT (ApplyTT @x3 @x5) @x4)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.fst(27,33-27,65)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.fst(27,33-27,65)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_d348069c97a05bf0255ba9f6faec1321.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_d348069c97a05bf0255ba9f6faec1321))
  :named refinement_interpretation_Tm_refine_d348069c97a05bf0255ba9f6faec1321))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(26,22-26,74); use=FStar.Algebra.CommMonoid.fst(26,22-26,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0f4d2fc391b386a484bd7ea17e292db4))
  :named refinement_kinding_Tm_refine_0f4d2fc391b386a484bd7ea17e292db4))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(24,23-24,49); use=FStar.Algebra.CommMonoid.fst(24,23-24,49)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_be4af639e032fcbb412191e58f56a5c8))
  :named refinement_kinding_Tm_refine_be4af639e032fcbb412191e58f56a5c8))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(27,33-27,65); use=FStar.Algebra.CommMonoid.fst(27,33-27,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d348069c97a05bf0255ba9f6faec1321))
  :named refinement_kinding_Tm_refine_d348069c97a05bf0255ba9f6faec1321))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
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
      (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Algebra.CommMonoid.cm @u1 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (FStar.Algebra.CommMonoid.cm @u1 @x8)))
    :qid subterm_ordering_FStar.Algebra.CommMonoid.CM))
  :named subterm_ordering_FStar.Algebra.CommMonoid.CM))
; Name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(23,4-23,8); use=FStar.Algebra.CommMonoid.fst(23,4-23,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.CommMonoid.fst(23,4-23,8); use=FStar.Algebra.CommMonoid.fst(23,4-23,8)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u0) @x1) @x2)
       (FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2))
      :pattern
       ((ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u0) @x1) @x2))
      :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2))
      :qid token_correspondence_FStar.Algebra.CommMonoid.__proj__CM__item__mult.1))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u0))
    :qid token_correspondence_FStar.Algebra.CommMonoid.__proj__CM__item__mult))
  :named token_correspondence_FStar.Algebra.CommMonoid.__proj__CM__item__mult))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,5-20,7); use=FStar.Algebra.CommMonoid.fst(20,5-20,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Algebra.CommMonoid.cm@tok @u0) @x1) (FStar.Algebra.CommMonoid.cm @u0 @x1))
    :pattern ((ApplyTT (FStar.Algebra.CommMonoid.cm@tok @u0) @x1))
    :pattern ((FStar.Algebra.CommMonoid.cm @u0 @x1))
    :qid token_correspondence_FStar.Algebra.CommMonoid.cm@tok))
  :named token_correspondence_FStar.Algebra.CommMonoid.cm@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(23,4-23,8); use=FStar.Algebra.CommMonoid.fst(23,4-23,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.cm @u0 @x1)))
     (HasType
      (FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2)
      (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2))
    :qid typing_FStar.Algebra.CommMonoid.__proj__CM__item__mult))
  :named typing_FStar.Algebra.CommMonoid.__proj__CM__item__mult))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(22,4-22,8); use=FStar.Algebra.CommMonoid.fst(22,4-22,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.cm @u0 @x1)))
     (HasType (FStar.Algebra.CommMonoid.__proj__CM__item__unit @u0 @x1 @x2) @x1))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__unit @u0 @x1 @x2))
    :qid typing_FStar.Algebra.CommMonoid.__proj__CM__item__unit))
  :named typing_FStar.Algebra.CommMonoid.__proj__CM__item__unit))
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
(declare-fun uu___1031 () Universe)
(declare-fun label_6 () Bool)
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
     (FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_2125aabd41236a7b4afc7e0af5c07cda))
  :named @kick_partial_app_2125aabd41236a7b4afc7e0af5c07cda))

(declare-fun Tm_refine_b512a90533e7f2350aa5f5026843d49a (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b512a90533e7f2350aa5f5026843d49a @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b512a90533e7f2350aa5f5026843d49a @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b512a90533e7f2350aa5f5026843d49a))
  :named refinement_kinding_Tm_refine_b512a90533e7f2350aa5f5026843d49a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b512a90533e7f2350aa5f5026843d49a @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Sequence.Permutation.fst(210,4-217,25)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.Sequence.Permutation.fst(210,4-211,32); use=FStar.Sequence.Permutation.fst(210,4-217,25)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 @x3)
            ;; def=FStar.Sequence.Permutation.fst(210,26-210,50); use=FStar.Sequence.Permutation.fst(210,4-217,25)
            (=
             (ApplyTT
              (ApplyTT
               (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u2) @x3) @x4)
               @x5)
              @x6)
             (ApplyTT
              (ApplyTT
               (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u2) @x3) @x4)
               @x6)
              @x5)))
           :qid refinement_interpretation_Tm_refine_b512a90533e7f2350aa5f5026843d49a.2)))
        :qid refinement_interpretation_Tm_refine_b512a90533e7f2350aa5f5026843d49a.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b512a90533e7f2350aa5f5026843d49a @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b512a90533e7f2350aa5f5026843d49a))
  :named refinement_interpretation_Tm_refine_b512a90533e7f2350aa5f5026843d49a))
; haseq for Tm_refine_b512a90533e7f2350aa5f5026843d49a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b512a90533e7f2350aa5f5026843d49a @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b512a90533e7f2350aa5f5026843d49a @u0 @x1 @x2))))
    :qid haseqTm_refine_b512a90533e7f2350aa5f5026843d49a))
  :named haseqTm_refine_b512a90533e7f2350aa5f5026843d49a))















(declare-fun Tm_refine_c9bb81ce2997b7849c4289d585a08889 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(213,4-214,34); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c9bb81ce2997b7849c4289d585a08889 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c9bb81ce2997b7849c4289d585a08889 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c9bb81ce2997b7849c4289d585a08889))
  :named refinement_kinding_Tm_refine_c9bb81ce2997b7849c4289d585a08889))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(213,4-214,34); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c9bb81ce2997b7849c4289d585a08889 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Sequence.Permutation.fst(213,4-214,34); use=FStar.Sequence.Permutation.fst(210,4-217,25)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x6 @x3) (HasType @x7 @x3))
         ;; def=FStar.Sequence.Permutation.fst(213,28-213,74); use=FStar.Sequence.Permutation.fst(210,4-217,25)
         (=
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u2) @x3) @x4)
            @x5)
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u2) @x3) @x4)
             @x6)
            @x7))
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u2) @x3) @x4)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u2) @x3) @x4)
              @x5)
             @x6))
           @x7)))
        :qid refinement_interpretation_Tm_refine_c9bb81ce2997b7849c4289d585a08889.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c9bb81ce2997b7849c4289d585a08889 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c9bb81ce2997b7849c4289d585a08889))
  :named refinement_interpretation_Tm_refine_c9bb81ce2997b7849c4289d585a08889))
; haseq for Tm_refine_c9bb81ce2997b7849c4289d585a08889
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(213,4-214,34); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c9bb81ce2997b7849c4289d585a08889 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c9bb81ce2997b7849c4289d585a08889 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c9bb81ce2997b7849c4289d585a08889))
  :named haseqTm_refine_c9bb81ce2997b7849c4289d585a08889))
; x: a -> squash (forall (y: a) (z: a). m.mult x (m.mult y z) == m.mult (m.mult x y) z)
(declare-fun Tm_arrow_c523db1427ac63e21663746b598bd8bd (Term Universe Term) Term)
; kinding_Tm_arrow_c523db1427ac63e21663746b598bd8bd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(204,22-204,23); use=FStar.Sequence.Permutation.fst(204,33-217,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_c523db1427ac63e21663746b598bd8bd @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_c523db1427ac63e21663746b598bd8bd @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_c523db1427ac63e21663746b598bd8bd))
  :named kinding_Tm_arrow_c523db1427ac63e21663746b598bd8bd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(204,22-204,23); use=FStar.Sequence.Permutation.fst(204,33-217,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c523db1427ac63e21663746b598bd8bd @x2 @u3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c523db1427ac63e21663746b598bd8bd @x2 @u3 @x4)))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_c523db1427ac63e21663746b598bd8bd))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_c523db1427ac63e21663746b598bd8bd))
; interpretation_Tm_arrow_c523db1427ac63e21663746b598bd8bd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(204,22-204,23); use=FStar.Sequence.Permutation.fst(204,33-217,25)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c523db1427ac63e21663746b598bd8bd @x1 @u2 @x3))
     (and
      ;; def=FStar.Sequence.Permutation.fst(204,22-204,23); use=FStar.Sequence.Permutation.fst(204,33-217,25)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_c9bb81ce2997b7849c4289d585a08889 @u2 @x1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_c523db1427ac63e21663746b598bd8bd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c523db1427ac63e21663746b598bd8bd @x1 @u2 @x3)))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_c523db1427ac63e21663746b598bd8bd))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_c523db1427ac63e21663746b598bd8bd))




(declare-fun Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550))
  :named refinement_kinding_Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Sequence.Permutation.fst(210,4-217,25)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.Sequence.Permutation.fst(213,4-214,34); use=FStar.Sequence.Permutation.fst(210,4-217,25)
         (forall ((@x6 Term) (@x7 Term))
          (! (implies
            (and (HasType @x6 @x3) (HasType @x7 @x3))
            ;; def=FStar.Sequence.Permutation.fst(213,28-213,74); use=FStar.Sequence.Permutation.fst(210,4-217,25)
            (=
             (ApplyTT
              (ApplyTT
               (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u2) @x3) @x4)
               @x5)
              (ApplyTT
               (ApplyTT
                (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u2) @x3) @x4)
                @x6)
               @x7))
             (ApplyTT
              (ApplyTT
               (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u2) @x3) @x4)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u2) @x3)
                  @x4)
                 @x5)
                @x6))
              @x7)))
           :qid refinement_interpretation_Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550.2)))
        :qid refinement_interpretation_Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550))
  :named refinement_interpretation_Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550))
; haseq for Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550 @u0 @x1 @x2))))
    :qid haseqTm_refine_955fb5edee8a06c1a4f8c3c7ecb51550))
  :named haseqTm_refine_955fb5edee8a06c1a4f8c3c7ecb51550))








(declare-fun Tm_refine_b9cefb7f3dfe8993daf4f583b28d3195 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(216,24-216,44); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9cefb7f3dfe8993daf4f583b28d3195 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b9cefb7f3dfe8993daf4f583b28d3195 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b9cefb7f3dfe8993daf4f583b28d3195))
  :named refinement_kinding_Tm_refine_b9cefb7f3dfe8993daf4f583b28d3195))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(216,24-216,44); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b9cefb7f3dfe8993daf4f583b28d3195 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Sequence.Permutation.fst(216,24-216,44); use=FStar.Sequence.Permutation.fst(210,4-217,25)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u2) @x3) @x4)
         @x5)
        (FStar.Algebra.CommMonoid.__proj__CM__item__unit @u2 @x3 @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b9cefb7f3dfe8993daf4f583b28d3195 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b9cefb7f3dfe8993daf4f583b28d3195))
  :named refinement_interpretation_Tm_refine_b9cefb7f3dfe8993daf4f583b28d3195))
; haseq for Tm_refine_b9cefb7f3dfe8993daf4f583b28d3195
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(216,24-216,44); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b9cefb7f3dfe8993daf4f583b28d3195 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b9cefb7f3dfe8993daf4f583b28d3195 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b9cefb7f3dfe8993daf4f583b28d3195))
  :named haseqTm_refine_b9cefb7f3dfe8993daf4f583b28d3195))
; x: a -> squash (m.mult x m.unit == x)
(declare-fun Tm_arrow_1de106efd5452538e24ab1d0bfe556b5 (Term Universe Term) Term)
; kinding_Tm_arrow_1de106efd5452538e24ab1d0bfe556b5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(204,22-204,23); use=FStar.Sequence.Permutation.fst(204,33-217,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_1de106efd5452538e24ab1d0bfe556b5 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_1de106efd5452538e24ab1d0bfe556b5 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_1de106efd5452538e24ab1d0bfe556b5))
  :named kinding_Tm_arrow_1de106efd5452538e24ab1d0bfe556b5))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(204,22-204,23); use=FStar.Sequence.Permutation.fst(204,33-217,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1de106efd5452538e24ab1d0bfe556b5 @x2 @u3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1de106efd5452538e24ab1d0bfe556b5 @x2 @u3 @x4)))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_1de106efd5452538e24ab1d0bfe556b5))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_1de106efd5452538e24ab1d0bfe556b5))
; interpretation_Tm_arrow_1de106efd5452538e24ab1d0bfe556b5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(204,22-204,23); use=FStar.Sequence.Permutation.fst(204,33-217,25)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1de106efd5452538e24ab1d0bfe556b5 @x1 @u2 @x3))
     (and
      ;; def=FStar.Sequence.Permutation.fst(204,22-204,23); use=FStar.Sequence.Permutation.fst(204,33-217,25)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_b9cefb7f3dfe8993daf4f583b28d3195 @u2 @x1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_1de106efd5452538e24ab1d0bfe556b5.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1de106efd5452538e24ab1d0bfe556b5 @x1 @u2 @x3)))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_1de106efd5452538e24ab1d0bfe556b5))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_1de106efd5452538e24ab1d0bfe556b5))

(declare-fun Tm_refine_16cc164cbe06847fa3693182517d89d6 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_16cc164cbe06847fa3693182517d89d6 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_16cc164cbe06847fa3693182517d89d6 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_16cc164cbe06847fa3693182517d89d6))
  :named refinement_kinding_Tm_refine_16cc164cbe06847fa3693182517d89d6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_16cc164cbe06847fa3693182517d89d6 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Sequence.Permutation.fst(210,4-217,25)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.Sequence.Permutation.fst(216,24-216,44); use=FStar.Sequence.Permutation.fst(210,4-217,25)
         (=
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u2) @x3) @x4)
            @x5)
           (FStar.Algebra.CommMonoid.__proj__CM__item__unit @u2 @x3 @x4))
          @x5))
        :qid refinement_interpretation_Tm_refine_16cc164cbe06847fa3693182517d89d6.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_16cc164cbe06847fa3693182517d89d6 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_16cc164cbe06847fa3693182517d89d6))
  :named refinement_interpretation_Tm_refine_16cc164cbe06847fa3693182517d89d6))
; haseq for Tm_refine_16cc164cbe06847fa3693182517d89d6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Sequence.Permutation.fst(210,4-217,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_16cc164cbe06847fa3693182517d89d6 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_16cc164cbe06847fa3693182517d89d6 @u0 @x1 @x2))))
    :qid haseqTm_refine_16cc164cbe06847fa3693182517d89d6))
  :named haseqTm_refine_16cc164cbe06847fa3693182517d89d6))













; Encoding query formula : forall (a: Type) (m: FStar.Algebra.CommMonoid.cm a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (x: a) (y: a). {:pattern m.mult x y} m.mult x y == m.mult y x) /\
;         (forall (x: a) (y: a) (z: a). {:pattern m.mult x (m.mult y z)}
;             m.mult x (m.mult y z) == m.mult (m.mult x y) z) /\
;         (forall (x: a). {:pattern m.mult x m.unit} m.mult x m.unit == x) ==>
;         p pure_result) ==>
;     (forall (b: Prims.squash (forall (x: a) (y: a). m.mult x y == m.mult y x))
;         (any_result: Prims.squash (forall (x: a) (y: a). m.mult x y == m.mult y x)).
;         (forall (x: a).
;             (* - Could not prove post-condition *)
;             forall (y: a).
;               (* - Could not prove post-condition *)
;               forall (z: a).
;                 (* - Could not prove post-condition *)
;                 forall (pure_result: Prims.unit).
;                   m.mult (m.mult x y) z == m.mult x (m.mult y z) ==>
;                   m.mult x (m.mult y z) == m.mult (m.mult x y) z) /\
;         (forall (any_result:
;             (x: a
;                 -> Prims.squash (forall (y: a) (z: a).
;                         m.mult x (m.mult y z) == m.mult (m.mult x y) z)))
;             (any_result:
;             Prims.squash (forall (x: a) (y: a) (z: a).
;                   m.mult x (m.mult y z) == m.mult (m.mult x y) z))
;             (any_result:
;             Prims.squash (forall (x: a) (y: a) (z: a).
;                   m.mult x (m.mult y z) == m.mult (m.mult x y) z)).
;             (forall (x: a).
;                 (* - Could not prove post-condition *)
;                 forall (pure_result: Prims.unit). m.mult m.unit x == x ==> m.mult x m.unit == x) /\
;             (forall (any_result: (x: a -> Prims.squash (m.mult x m.unit == x)))
;                 (any_result: Prims.squash (forall (x: a). m.mult x m.unit == x))
;                 (any_result: Prims.squash (forall (x: a). m.mult x m.unit == x)).
;                 p any_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elim_monoid_laws’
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
       (HasType @x0 (Tm_type uu___1031))
       (HasType @x1 (FStar.Algebra.CommMonoid.cm uu___1031 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(210,4-217,25)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Sequence.Permutation.fst(206,10-206,71); use=FStar.Sequence.Permutation.fst(210,4-217,25)
              (forall ((@x4 Term) (@x5 Term))
               (! (implies
                 (and (HasType @x4 @x0) (HasType @x5 @x0))
                 ;; def=FStar.Sequence.Permutation.fst(206,46-206,70); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                 (or
                  label_2
                  ;; def=FStar.Sequence.Permutation.fst(206,46-206,70); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031) @x0)
                      @x1)
                     @x4)
                    @x5)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031) @x0)
                      @x1)
                     @x5)
                    @x4))))
                :pattern
                 ((ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031) @x0)
                     @x1)
                    @x4)
                   @x5))
                :qid @query.3))
              ;; def=FStar.Sequence.Permutation.fst(207,10-207,106); use=FStar.Sequence.Permutation.fst(210,4-217,25)
              (forall ((@x4 Term) (@x5 Term) (@x6 Term))
               (! (implies
                 (and (HasType @x4 @x0) (HasType @x5 @x0) (HasType @x6 @x0))
                 ;; def=FStar.Sequence.Permutation.fst(207,59-207,105); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                 (or
                  label_3
                  ;; def=FStar.Sequence.Permutation.fst(207,59-207,105); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031) @x0)
                      @x1)
                     @x4)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031) @x0)
                       @x1)
                      @x5)
                     @x6))
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031) @x0)
                      @x1)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031) @x0)
                        @x1)
                       @x4)
                      @x5))
                    @x6))))
                :pattern
                 ((ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031) @x0)
                     @x1)
                    @x4)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031) @x0)
                      @x1)
                     @x5)
                    @x6)))
                :qid @query.4))
              ;; def=FStar.Sequence.Permutation.fst(208,10-208,70); use=FStar.Sequence.Permutation.fst(210,4-217,25)
              (forall ((@x4 Term))
               (! (implies
                 (HasType @x4 @x0)
                 ;; def=FStar.Sequence.Permutation.fst(208,49-208,69); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                 (or
                  label_4
                  ;; def=FStar.Sequence.Permutation.fst(208,49-208,69); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031) @x0)
                      @x1)
                     @x4)
                    (FStar.Algebra.CommMonoid.__proj__CM__item__unit uu___1031 @x0 @x1))
                   @x4)))
                :pattern
                 ((ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031) @x0)
                     @x1)
                    @x4)
                   (FStar.Algebra.CommMonoid.__proj__CM__item__unit uu___1031 @x0 @x1)))
                :qid @query.5)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(210,4-217,25)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(210,4-217,25)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(210,4-217,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(210,4-217,25)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Sequence.Permutation.fst(210,4-217,25)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 (Tm_refine_b512a90533e7f2350aa5f5026843d49a uu___1031 @x0 @x1))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(210,4-217,25)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (Tm_refine_b512a90533e7f2350aa5f5026843d49a uu___1031 @x0 @x1))
               ;; def=Prims.fst(427,77-427,89); use=FStar.Sequence.Permutation.fst(210,4-217,25)
               (and
                ;; def=FStar.Sequence.Permutation.fst(210,4-217,25); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 @x0)
                   ;; def=FStar.Sequence.Permutation.fst(213,4-214,34); use=FStar.Sequence.Permutation.fst(213,4-214,34)
                   (forall ((@x6 Term))
                    (! (implies
                      (HasType @x6 @x0)
                      ;; def=FStar.Sequence.Permutation.fst(213,4-214,34); use=FStar.Sequence.Permutation.fst(213,4-214,34)
                      (forall ((@x7 Term))
                       (! (implies
                         (HasType @x7 @x0)
                         ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(214,13-214,26)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 Prims.unit)
                             ;; def=FStar.Algebra.CommMonoid.fst(26,28-26,74); use=FStar.Sequence.Permutation.fst(214,13-214,26)
                             (=
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031)
                                  @x0)
                                 @x1)
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031)
                                    @x0)
                                   @x1)
                                  @x5)
                                 @x6))
                               @x7)
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031)
                                  @x0)
                                 @x1)
                                @x5)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031)
                                   @x0)
                                  @x1)
                                 @x6)
                                @x7))))
                            ;; def=FStar.Sequence.Permutation.fst(213,28-213,74); use=FStar.Sequence.Permutation.fst(214,9-214,34)
                            (or
                             label_5
                             ;; def=FStar.Sequence.Permutation.fst(213,28-213,74); use=FStar.Sequence.Permutation.fst(214,9-214,34)
                             (=
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031)
                                  @x0)
                                 @x1)
                                @x5)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031)
                                   @x0)
                                  @x1)
                                 @x6)
                                @x7))
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031)
                                  @x0)
                                 @x1)
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031)
                                    @x0)
                                   @x1)
                                  @x5)
                                 @x6))
                               @x7))))
                           :qid @query.11)))
                        :qid @query.10)))
                     :qid @query.9)))
                  :qid @query.8))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 (Tm_arrow_c523db1427ac63e21663746b598bd8bd @x0 uu___1031 @x1))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                   (forall ((@x6 Term))
                    (! (implies
                      (HasType @x6 (Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550 uu___1031 @x0 @x1))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                      (forall ((@x7 Term))
                       (! (implies
                         (HasType @x7 (Tm_refine_955fb5edee8a06c1a4f8c3c7ecb51550 uu___1031 @x0 @x1))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                         (and
                          ;; def=FStar.Sequence.Permutation.fst(210,4-217,25); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                          (forall ((@x8 Term))
                           (! (implies
                             (HasType @x8 @x0)
                             ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(217,13-217,21)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType @x9 Prims.unit)
                                 ;; def=FStar.Algebra.CommMonoid.fst(24,29-24,49); use=FStar.Sequence.Permutation.fst(217,13-217,21)
                                 (=
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031)
                                      @x0)
                                     @x1)
                                    (FStar.Algebra.CommMonoid.__proj__CM__item__unit
                                     uu___1031
                                     @x0
                                     @x1))
                                   @x8)
                                  @x8))
                                ;; def=FStar.Sequence.Permutation.fst(216,24-216,44); use=FStar.Sequence.Permutation.fst(217,9-217,25)
                                (or
                                 label_6
                                 ;; def=FStar.Sequence.Permutation.fst(216,24-216,44); use=FStar.Sequence.Permutation.fst(217,9-217,25)
                                 (=
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___1031)
                                      @x0)
                                     @x1)
                                    @x8)
                                   (FStar.Algebra.CommMonoid.__proj__CM__item__unit
                                    uu___1031
                                    @x0
                                    @x1))
                                  @x8)))
                               :qid @query.16)))
                            :qid @query.15))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                          (forall ((@x8 Term))
                           (! (implies
                             (HasType
                              @x8
                              (Tm_arrow_1de106efd5452538e24ab1d0bfe556b5 @x0 uu___1031 @x1))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                             (forall ((@x9 Term))
                              (! (implies
                                (HasType
                                 @x9
                                 (Tm_refine_16cc164cbe06847fa3693182517d89d6 uu___1031 @x0 @x1))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (HasType
                                    @x10
                                    (Tm_refine_16cc164cbe06847fa3693182517d89d6 uu___1031 @x0 @x1))
                                   ;; def=Prims.fst(419,90-419,102); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                                   (Valid
                                    ;; def=Prims.fst(419,90-419,102); use=FStar.Sequence.Permutation.fst(210,4-217,25)
                                    (ApplyTT @x2 @x10)))
                                  :qid @query.19)))
                               :qid @query.18)))
                            :qid @query.17))))
                        :qid @query.14)))
                     :qid @query.13)))
                  :qid @query.12))))
              :qid @query.7)))
           :qid @query.6)))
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

; QUERY ID: (FStar.Sequence.Permutation.elim_monoid_laws, 1)
; STATUS: unsat
