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
(declare-fun FStar.Algebra.Monoid.__proj__Monoid__item__mult (Universe Term Term) Term)
(declare-fun FStar.Algebra.Monoid.__proj__Monoid__item__unit (Universe Term Term) Term)
(declare-fun FStar.Algebra.Monoid.associativity_lemma (Universe Term Term) Term)
(declare-fun FStar.Algebra.Monoid.left_unitality_lemma (Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Algebra.Monoid.monoid (Universe Term) Term)
; token
(declare-fun FStar.Algebra.Monoid.monoid@tok (Universe) Term)
(declare-fun FStar.Algebra.Monoid.right_unitality_lemma (Universe Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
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
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Algebra.Monoid.Monoid ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 147)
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
   (! (= 147 (Term_constr_id (FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
    :pattern ((FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid constructor_distinct_FStar.Algebra.Monoid.Monoid))
  :named constructor_distinct_FStar.Algebra.Monoid.Monoid))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.Monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(39,5-39,11); use=FStar.Algebra.Monoid.fst(39,5-39,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 138 (Term_constr_id (FStar.Algebra.Monoid.monoid @u0 @x1)))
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
   (! (= 139 (Term_constr_id (FStar.Algebra.Monoid.monoid@tok @u0)))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
(declare-fun uu___174 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (m: Type) (u628: m) (mult: (_: m -> _: m -> m)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.Algebra.Monoid.monoid m)).
;     FStar.Algebra.Monoid.right_unitality_lemma m u628 mult /\
;     FStar.Algebra.Monoid.left_unitality_lemma m u628 mult /\
;     FStar.Algebra.Monoid.associativity_lemma m mult /\
;     (forall (pure_result: FStar.Algebra.Monoid.monoid m).
;         pure_result.unit == u628 /\ pure_result.mult == mult ==> p pure_result) ==>
;     FStar.Algebra.Monoid.right_unitality_lemma m u628 mult /\
;     (forall (any_result: Prims.unit).
;         FStar.Algebra.Monoid.left_unitality_lemma m u628 mult /\
;         (forall (any_result: Prims.unit).
;             FStar.Algebra.Monoid.associativity_lemma m mult /\
;             (forall (any_result: Prims.unit) (any_result: FStar.Algebra.Monoid.monoid m).
;                 any_result == FStar.Algebra.Monoid.Monoid u628 mult () () () ==>
;                 (forall (return_val: FStar.Algebra.Monoid.monoid m).
;                     return_val == any_result ==> p return_val))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intro_monoid’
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
       (HasType @x0 (Tm_type uu___174))
       (HasType @x1 @x0)
       (HasType @x2 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 uu___174)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post uu___174 (FStar.Algebra.Monoid.monoid uu___174 @x0)))
          ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(54,2-54,24)
          (Valid
           ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(54,2-54,24)
           (FStar.Algebra.Monoid.right_unitality_lemma uu___174 @x0 @x1 @x2))
          ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(54,2-54,24)
          (Valid
           ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(54,2-54,24)
           (FStar.Algebra.Monoid.left_unitality_lemma uu___174 @x0 @x1 @x2))
          ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(54,2-54,24)
          (Valid
           ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(54,2-54,24)
           (FStar.Algebra.Monoid.associativity_lemma uu___174 @x0 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(54,2-54,24)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 (FStar.Algebra.Monoid.monoid uu___174 @x0)))
              ;; def=FStar.Algebra.Monoid.fst(52,24-52,44); use=FStar.Algebra.Monoid.fst(54,2-54,24)
              (or
               label_2
               ;; def=FStar.Algebra.Monoid.fst(52,24-52,44); use=FStar.Algebra.Monoid.fst(54,2-54,24)
               (= (FStar.Algebra.Monoid.__proj__Monoid__item__unit uu___174 @x0 @x4) @x1))
              ;; def=FStar.Algebra.Monoid.fst(52,48-52,71); use=FStar.Algebra.Monoid.fst(54,2-54,24)
              (or
               label_3
               ;; def=FStar.Algebra.Monoid.fst(52,48-52,71); use=FStar.Algebra.Monoid.fst(54,2-54,24)
               (= (FStar.Algebra.Monoid.__proj__Monoid__item__mult uu___174 @x0 @x4) @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(54,2-54,24)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(54,2-54,24)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(54,2-54,24)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(54,2-54,24)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.Monoid.fst(54,2-54,24)
         (and
          ;; def=FStar.Algebra.Monoid.fst(43,27-43,62); use=FStar.Algebra.Monoid.fst(54,16-54,18)
          (or
           label_4
           ;; def=FStar.Algebra.Monoid.fst(43,27-43,62); use=FStar.Algebra.Monoid.fst(54,16-54,18)
           (Valid
            ;; def=FStar.Algebra.Monoid.fst(43,27-43,62); use=FStar.Algebra.Monoid.fst(54,16-54,18)
            (FStar.Algebra.Monoid.right_unitality_lemma uu___174 @x0 @x1 @x2)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.Monoid.fst(54,2-54,24)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 Prims.unit)
             ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.Monoid.fst(54,2-54,24)
             (and
              ;; def=FStar.Algebra.Monoid.fst(44,26-44,60); use=FStar.Algebra.Monoid.fst(54,19-54,21)
              (or
               label_5
               ;; def=FStar.Algebra.Monoid.fst(44,26-44,60); use=FStar.Algebra.Monoid.fst(54,19-54,21)
               (Valid
                ;; def=FStar.Algebra.Monoid.fst(44,26-44,60); use=FStar.Algebra.Monoid.fst(54,19-54,21)
                (FStar.Algebra.Monoid.left_unitality_lemma uu___174 @x0 @x1 @x2)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.Monoid.fst(54,2-54,24)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 Prims.unit)
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.Monoid.fst(54,2-54,24)
                 (and
                  ;; def=FStar.Algebra.Monoid.fst(45,25-45,53); use=FStar.Algebra.Monoid.fst(54,22-54,24)
                  (or
                   label_6
                   ;; def=FStar.Algebra.Monoid.fst(45,25-45,53); use=FStar.Algebra.Monoid.fst(54,22-54,24)
                   (Valid
                    ;; def=FStar.Algebra.Monoid.fst(45,25-45,53); use=FStar.Algebra.Monoid.fst(54,22-54,24)
                    (FStar.Algebra.Monoid.associativity_lemma uu___174 @x0 @x2)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.Monoid.fst(54,2-54,24)
                  (forall ((@x6 Term))
                   (! (implies
                     (HasType @x6 Prims.unit)
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.Monoid.fst(54,2-54,24)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (FStar.Algebra.Monoid.monoid uu___174 @x0))
                         ;; def=FStar.Algebra.Monoid.fst(50,9-54,24); use=FStar.Algebra.Monoid.fst(54,2-54,24)
                         (=
                          @x7
                          (FStar.Algebra.Monoid.Monoid uu___174 @x0 @x1 @x2 Tm_unit Tm_unit Tm_unit)))
                        ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 (FStar.Algebra.Monoid.monoid uu___174 @x0))
                            ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                            (= @x8 @x7))
                           ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                           (Valid
                            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                            (ApplyTT @x3 @x8)))
                          :qid @query.7)))
                       :qid @query.6)))
                    :qid @query.5))))
                :qid @query.4))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.Monoid.intro_monoid, 1)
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; x: nat -> y: nat -> nat
(declare-fun Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba () Term)
; kinding_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba (Tm_type U_zero))
  :named kinding_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(60,17-60,27); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
    :qid FStar.Algebra.Monoid_pre_typing_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
  :named FStar.Algebra.Monoid_pre_typing_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
; interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(60,17-60,27); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba)
     (and
      ;; def=FStar.Algebra.Monoid.fst(60,17-60,27); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.nat) (HasType @x2 Prims.nat))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.nat))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.Monoid.fst(60,17-60,27); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))

(declare-fun Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 () Term)
; typing_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba)
  :named typing_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76))
; interpretation_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(60,30-60,35); use=FStar.Algebra.Monoid.fst(60,30-60,35)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 @x0) @x1)
     (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 @x0) @x1))
    :qid interpretation_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76))
  :named interpretation_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76))
; Encoding query formula : (forall (x: Prims.nat) (y: Prims.nat). (* - Could not prove post-condition *) x + y >= 0) /\
; (forall (any_result: (x: Prims.nat -> y: Prims.nat -> Prims.nat)).
;     (fun x y -> x + y <: Prims.nat) == any_result ==>
;     FStar.Algebra.Monoid.right_unitality_lemma Prims.nat 0 any_result /\
;     FStar.Algebra.Monoid.left_unitality_lemma Prims.nat 0 any_result /\
;     FStar.Algebra.Monoid.associativity_lemma Prims.nat any_result)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let nat_plus_monoid’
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
   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
   (and
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Algebra.Monoid.fst(60,30-60,35)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.Algebra.Monoid.fst(60,30-60,35)
        (>= (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba)
        ;; def=FStar.Algebra.Monoid.fst(60,6-60,35); use=FStar.Algebra.Monoid.fst(60,6-60,35)
        (= Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 @x0))
       ;; def=FStar.Algebra.Monoid.fst(51,14-51,109); use=FStar.Algebra.Monoid.fst(61,2-61,14)
       (and
        ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(61,2-61,14)
        (or
         label_2
         ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(61,2-61,14)
         (Valid
          ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(61,2-61,14)
          (FStar.Algebra.Monoid.right_unitality_lemma U_zero Prims.nat (BoxInt 0) @x0)))
        ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(61,2-61,14)
        (or
         label_3
         ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(61,2-61,14)
         (Valid
          ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(61,2-61,14)
          (FStar.Algebra.Monoid.left_unitality_lemma U_zero Prims.nat (BoxInt 0) @x0)))
        ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(61,2-61,14)
        (or
         label_4
         ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(61,2-61,14)
         (Valid
          ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(61,2-61,14)
          (FStar.Algebra.Monoid.associativity_lemma U_zero Prims.nat @x0)))))
      :qid @query.1))))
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

; QUERY ID: (FStar.Algebra.Monoid.nat_plus_monoid, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Addition@tok () Term)
; _: int -> _: int -> int
(declare-fun Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 () Term)
; interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623)
     (and
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
    :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
  :named Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
; function token typing
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Prims.op_Addition@tok Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
     ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x1) @x2) (Prims.op_Addition @x1 @x2))
       :pattern ((Prims.op_Addition @x1 @x2))
       :qid function_token_typing_Prims.op_Addition.1)))
    :pattern ((ApplyTT @x0 Prims.op_Addition@tok))
    :qid function_token_typing_Prims.op_Addition))
  :named function_token_typing_Prims.op_Addition))
; kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (HasType Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 (Tm_type U_zero))
  :named kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! (IsTotFun Prims.op_Addition@tok) :named primitive_tot_fun_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term))
   (! (IsTotFun (ApplyTT Prims.op_Addition@tok @x0))
    :pattern ((ApplyTT Prims.op_Addition@tok @x0))
    :qid primitive_tot_fun_Prims.op_Addition.1))
  :named primitive_tot_fun_Prims.op_Addition.1))
; Name-token correspondence
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1) (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1))
    :qid token_correspondence_Prims.op_Addition))
  :named token_correspondence_Prims.op_Addition))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Addition@tok))
  :named @kick_partial_app_e6040789326ec4b020bc6baa631c67f4))


; Encoding query formula : FStar.Algebra.Monoid.right_unitality_lemma Prims.int 0 Prims.op_Addition /\
; FStar.Algebra.Monoid.left_unitality_lemma Prims.int 0 Prims.op_Addition /\
; FStar.Algebra.Monoid.associativity_lemma Prims.int Prims.op_Addition
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int_plus_monoid’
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
   ;; def=FStar.Algebra.Monoid.fst(51,14-51,109); use=FStar.Algebra.Monoid.fst(64,2-64,14)
   (and
    ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(64,2-64,14)
    (or
     label_1
     ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(64,2-64,14)
     (Valid
      ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(64,2-64,14)
      (FStar.Algebra.Monoid.right_unitality_lemma U_zero Prims.int (BoxInt 0) Prims.op_Addition@tok)))
    ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(64,2-64,14)
    (or
     label_2
     ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(64,2-64,14)
     (Valid
      ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(64,2-64,14)
      (FStar.Algebra.Monoid.left_unitality_lemma U_zero Prims.int (BoxInt 0) Prims.op_Addition@tok)))
    ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(64,2-64,14)
    (or
     label_3
     ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(64,2-64,14)
     (Valid
      ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(64,2-64,14)
      (FStar.Algebra.Monoid.associativity_lemma U_zero Prims.int Prims.op_Addition@tok)))))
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

; QUERY ID: (FStar.Algebra.Monoid.int_plus_monoid, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.singleton (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
; [@@@ strictly_positive]p: prop -> [@@@ strictly_positive]q: prop -> prop
(declare-fun Tm_arrow_ff675e7e03481b1254271b87c64a15e2 () Term)
(declare-fun Tm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9 (Universe Term Term) Term)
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
; haseq for Tm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9
;;; Fact-ids: Name FStar.Pervasives.singleton; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(633,38-633,52); use=FStar.Pervasives.fsti(633,38-633,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9 @u0 @x1 @x2))))
    :qid haseqTm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9))
  :named haseqTm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9))
; kinding_Tm_arrow_ff675e7e03481b1254271b87c64a15e2
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (HasType Tm_arrow_ff675e7e03481b1254271b87c64a15e2 (Tm_type U_zero))
  :named kinding_Tm_arrow_ff675e7e03481b1254271b87c64a15e2))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.singleton; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(633,38-633,52); use=FStar.Pervasives.fsti(633,38-633,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.Pervasives.fsti(633,44-633,50); use=FStar.Pervasives.fsti(633,44-633,50)
      (= @x1 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9))
  :named refinement_interpretation_Tm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.singleton; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(633,38-633,52); use=FStar.Pervasives.fsti(633,38-633,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9))
  :named refinement_kinding_Tm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.singleton; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(633,4-633,13); use=FStar.Pervasives.fsti(633,4-633,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType
      (FStar.Pervasives.singleton @u0 @x1 @x2)
      (Tm_refine_3ea8e1033ec5cac95c3f87f0ced29ed9 @u0 @x2 @x1)))
    :pattern ((FStar.Pervasives.singleton @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.singleton))
  :named typing_FStar.Pervasives.singleton))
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
(push) ;; push{1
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

(declare-fun Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(73,39-73,64); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d))
  :named refinement_kinding_Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(73,39-73,64); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=FStar.Algebra.Monoid.fst(73,45-73,64); use=Prims.fst(422,7-422,10)
           (= (ApplyTT (ApplyTT @x2 @x3) @x4) @x4))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d))
  :named refinement_interpretation_Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d))
; haseq for Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(73,39-73,64); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x0 @x1 @x2))))
    :qid haseqTm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d))
  :named haseqTm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d))
; p: prop -> Lemma (ensures b b p == p)
(declare-fun Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 (Term Term) Term)
; kinding_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(73,31-73,64); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3))
  :named kinding_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(73,31-73,64); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x2 @x3)))
    :qid FStar.Algebra.Monoid_pre_typing_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3))
  :named FStar.Algebra.Monoid_pre_typing_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3))
; interpretation_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(73,31-73,64); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x1 @x2))
     (and
      ;; def=FStar.Algebra.Monoid.fst(73,31-73,64); use=Prims.fst(422,7-422,10)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.prop)
         (HasType (ApplyTT @x0 @x3) (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x1 @x2)))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3))
(declare-fun Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(78,40-78,65); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_012bcd968e4f958cde3ef315e32c8ae5))
  :named refinement_kinding_Tm_refine_012bcd968e4f958cde3ef315e32c8ae5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(78,40-78,65); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=FStar.Algebra.Monoid.fst(78,46-78,65); use=Prims.fst(422,7-422,10)
           (= (ApplyTT (ApplyTT @x2 @x3) @x4) @x3))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_012bcd968e4f958cde3ef315e32c8ae5.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_012bcd968e4f958cde3ef315e32c8ae5))
  :named refinement_interpretation_Tm_refine_012bcd968e4f958cde3ef315e32c8ae5))
; haseq for Tm_refine_012bcd968e4f958cde3ef315e32c8ae5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(78,40-78,65); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x0 @x1 @x2))))
    :qid haseqTm_refine_012bcd968e4f958cde3ef315e32c8ae5))
  :named haseqTm_refine_012bcd968e4f958cde3ef315e32c8ae5))
; p: prop -> Lemma (ensures b p b == p)
(declare-fun Tm_arrow_0977ec2e8740991028bb87c50bad269a (Term Term) Term)
; kinding_Tm_arrow_0977ec2e8740991028bb87c50bad269a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(78,32-78,65); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_0977ec2e8740991028bb87c50bad269a))
  :named kinding_Tm_arrow_0977ec2e8740991028bb87c50bad269a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(78,32-78,65); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x2 @x3)))
    :qid FStar.Algebra.Monoid_pre_typing_Tm_arrow_0977ec2e8740991028bb87c50bad269a))
  :named FStar.Algebra.Monoid_pre_typing_Tm_arrow_0977ec2e8740991028bb87c50bad269a))
; interpretation_Tm_arrow_0977ec2e8740991028bb87c50bad269a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(78,32-78,65); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x1 @x2))
     (and
      ;; def=FStar.Algebra.Monoid.fst(78,32-78,65); use=Prims.fst(422,7-422,10)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.prop)
         (HasType (ApplyTT @x0 @x3) (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x1 @x3 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0977ec2e8740991028bb87c50bad269a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x1 @x2)))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0977ec2e8740991028bb87c50bad269a))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_0977ec2e8740991028bb87c50bad269a))
(declare-fun Tm_refine_bc7da5704acd37a40f84289399f6cbf8 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(83,47-83,105); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bc7da5704acd37a40f84289399f6cbf8))
  :named refinement_kinding_Tm_refine_bc7da5704acd37a40f84289399f6cbf8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(83,47-83,105); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.Algebra.Monoid.fst(83,53-83,105); use=Prims.fst(422,7-422,10)
           (=
            (ApplyTT (ApplyTT @x2 (ApplyTT (ApplyTT @x2 @x3) @x4)) @x5)
            (ApplyTT (ApplyTT @x2 @x3) (ApplyTT (ApplyTT @x2 @x4) @x5))))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_bc7da5704acd37a40f84289399f6cbf8.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_bc7da5704acd37a40f84289399f6cbf8))
  :named refinement_interpretation_Tm_refine_bc7da5704acd37a40f84289399f6cbf8))
; haseq for Tm_refine_bc7da5704acd37a40f84289399f6cbf8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(83,47-83,105); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_bc7da5704acd37a40f84289399f6cbf8))
  :named haseqTm_refine_bc7da5704acd37a40f84289399f6cbf8))
; p1: prop -> p2: prop -> p3: prop -> Lemma (ensures b (b p1 p2) p3 == b p1 (b p2 p3))
(declare-fun Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 (Term) Term)
; kinding_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(83,39-83,105); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7))
  :named kinding_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(83,39-83,105); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x2)))
    :qid FStar.Algebra.Monoid_pre_typing_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7))
  :named FStar.Algebra.Monoid_pre_typing_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7))
; interpretation_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(83,39-83,105); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x1))
     (and
      ;; def=FStar.Algebra.Monoid.fst(83,39-83,105); use=Prims.fst(422,7-422,10)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x2 Prims.prop) (HasType @x3 Prims.prop) (HasType @x4 Prims.prop))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.Monoid.fst(83,39-83,105); use=Prims.fst(422,7-422,10)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.prop) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7.2))
      ;; def=FStar.Algebra.Monoid.fst(83,39-83,105); use=Prims.fst(422,7-422,10)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 Prims.prop) (HasType @x3 Prims.prop))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x1)))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7))

(declare-fun Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13 () Term)
; typing_Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13 Tm_arrow_ff675e7e03481b1254271b87c64a15e2)
  :named typing_Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13))
; interpretation_Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(71,33-71,39); use=FStar.Algebra.Monoid.fst(71,33-71,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13 @x0) @x1) (Prims.l_and @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13 @x0) @x1))
    :qid interpretation_Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13))
  :named interpretation_Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13))
; Encoding query formula : forall (b: Prims.prop).
;   FStar.Pervasives.singleton Prims.l_True == b ==>
;   (forall (b: (p: Prims.prop -> q: Prims.prop -> Prims.prop)).
;       (fun p q -> p /\ q <: Prims.prop) == b ==>
;       (forall (p: Prims.prop).
;           (* - Could not prove post-condition *)
;           forall (p: Prims.pure_post Prims.unit).
;             (forall (pure_result: Prims.unit). b b p == p ==> p pure_result) ==>
;             (b b p <==> p) /\
;             (forall (pure_result: Prims.unit).
;                 (b b p <==> p) ==>
;                 (forall (pure_result: Prims.unit).
;                     ((b b p <==> p) <==> b b p == p) ==> p pure_result))) /\
;       (forall (any_result: (p: Prims.prop -> FStar.Pervasives.Lemma (ensures b b p == p))).
;           (forall (p: Prims.prop).
;               (* - Could not prove post-condition *)
;               forall (p: Prims.pure_post Prims.unit).
;                 (forall (pure_result: Prims.unit). b p b == p ==> p pure_result) ==>
;                 (b p b <==> p) /\
;                 (forall (pure_result: Prims.unit).
;                     (b p b <==> p) ==>
;                     (forall (pure_result: Prims.unit).
;                         ((b p b <==> p) <==> b p b == p) ==> p pure_result))) /\
;           (forall (any_result: (p: Prims.prop -> FStar.Pervasives.Lemma (ensures b p b == p))).
;               (forall (p1: Prims.prop) (p2: Prims.prop) (p3: Prims.prop).
;                   (* - Could not prove post-condition *)
;                   forall (p: Prims.pure_post Prims.unit).
;                     (forall (pure_result: Prims.unit).
;                         b (b p1 p2) p3 == b p1 (b p2 p3) ==> p pure_result) ==>
;                     (b (b p1 p2) p3 <==> b p1 (b p2 p3)) /\
;                     (forall (pure_result: Prims.unit).
;                         (b (b p1 p2) p3 <==> b p1 (b p2 p3)) ==>
;                         (forall (pure_result: Prims.unit).
;                             ((b (b p1 p2) p3 <==> b p1 (b p2 p3)) <==>
;                               b (b p1 p2) p3 == b p1 (b p2 p3)) ==>
;                             p pure_result))) /\
;               (forall (any_result:
;                   (p1: Prims.prop -> p2: Prims.prop -> p3: Prims.prop
;                       -> FStar.Pervasives.Lemma (ensures b (b p1 p2) p3 == b p1 (b p2 p3))))
;                   (pure_result: Prims.unit).
;                   (forall (x: Prims.prop). b x b == x) ==>
;                   FStar.Algebra.Monoid.right_unitality_lemma Prims.prop b b /\
;                   (forall (pure_result: Prims.unit).
;                       FStar.Algebra.Monoid.right_unitality_lemma Prims.prop b b ==>
;                       (forall (pure_result: Prims.unit).
;                           (forall (x: Prims.prop). b b x == x) ==>
;                           FStar.Algebra.Monoid.left_unitality_lemma Prims.prop b b /\
;                           (forall (pure_result: Prims.unit).
;                               FStar.Algebra.Monoid.left_unitality_lemma Prims.prop b b ==>
;                               (forall (pure_result: Prims.unit).
;                                   (forall (x: Prims.prop) (y: Prims.prop) (z: Prims.prop).
;                                       b (b x y) z == b x (b y z)) ==>
;                                   FStar.Algebra.Monoid.associativity_lemma Prims.prop b /\
;                                   (forall (pure_result: Prims.unit).
;                                       FStar.Algebra.Monoid.associativity_lemma Prims.prop b ==>
;                                       FStar.Algebra.Monoid.right_unitality_lemma Prims.prop b b /\
;                                       FStar.Algebra.Monoid.left_unitality_lemma Prims.prop b b /\
;                                       FStar.Algebra.Monoid.associativity_lemma Prims.prop b)))))))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let conjunction_monoid’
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
   ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Prims.prop)
       ;; def=FStar.Algebra.Monoid.fst(70,6-70,31); use=FStar.Algebra.Monoid.fst(70,6-70,31)
       (= (FStar.Pervasives.singleton U_zero Prims.prop Prims.l_True) @x0))
      ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_ff675e7e03481b1254271b87c64a15e2)
          ;; def=FStar.Algebra.Monoid.fst(71,6-71,39); use=FStar.Algebra.Monoid.fst(71,6-71,39)
          (= Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13 @x1))
         ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
         (and
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.prop)
             ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(74,4-75,32)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (or label_1 (HasType @x4 Prims.unit))
                     ;; def=FStar.Algebra.Monoid.fst(73,45-73,64); use=FStar.Algebra.Monoid.fst(74,4-75,32)
                     (or
                      label_2
                      ;; def=FStar.Algebra.Monoid.fst(73,45-73,64); use=FStar.Algebra.Monoid.fst(74,4-75,32)
                      (= (ApplyTT (ApplyTT @x1 @x0) @x2) @x2)))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(74,4-75,32)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(74,4-75,32)
                     (ApplyTT @x3 @x4)))
                   :pattern
                    (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(74,4-75,32)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(74,4-75,32)
                      (ApplyTT @x3 @x4)))
                   :qid @query.4)))
                ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(74,4-74,10)
                (and
                 ;; def=FStar.Algebra.Monoid.fst(74,11-74,32); use=FStar.Algebra.Monoid.fst(74,4-74,10)
                 (or
                  label_3
                  ;; def=FStar.Algebra.Monoid.fst(74,11-74,32); use=FStar.Algebra.Monoid.fst(74,4-74,10)
                  (iff
                   ;; def=FStar.Algebra.Monoid.fst(74,12-74,24); use=FStar.Algebra.Monoid.fst(74,4-74,10)
                   (Valid
                    ;; def=FStar.Algebra.Monoid.fst(74,12-74,24); use=FStar.Algebra.Monoid.fst(74,4-74,10)
                    (ApplyTT (ApplyTT @x1 @x0) @x2))
                   ;; def=FStar.Algebra.Monoid.fst(73,29-73,30); use=FStar.Algebra.Monoid.fst(74,30-74,31)
                   (Valid
                    ;; def=FStar.Algebra.Monoid.fst(73,29-73,30); use=FStar.Algebra.Monoid.fst(74,30-74,31)
                    @x2)))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(74,4-74,10)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.unit)
                     ;; def=FStar.Algebra.Monoid.fst(74,11-74,32); use=FStar.Algebra.Monoid.fst(74,4-74,10)
                     (iff
                      ;; def=FStar.Algebra.Monoid.fst(74,12-74,24); use=FStar.Algebra.Monoid.fst(74,4-74,10)
                      (Valid
                       ;; def=FStar.Algebra.Monoid.fst(74,12-74,24); use=FStar.Algebra.Monoid.fst(74,4-74,10)
                       (ApplyTT (ApplyTT @x1 @x0) @x2))
                      ;; def=FStar.Algebra.Monoid.fst(73,29-73,30); use=FStar.Algebra.Monoid.fst(74,30-74,31)
                      (Valid
                       ;; def=FStar.Algebra.Monoid.fst(73,29-73,30); use=FStar.Algebra.Monoid.fst(74,30-74,31)
                       @x2)))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(75,12-75,17)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 Prims.unit)
                        ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=FStar.Algebra.Monoid.fst(75,12-75,17)
                        (iff
                         ;; def=FStar.PropositionalExtensionality.fst(41,21-41,33); use=FStar.Algebra.Monoid.fst(75,12-75,17)
                         (iff
                          ;; def=FStar.Algebra.Monoid.fst(75,18-75,30); use=FStar.Algebra.Monoid.fst(75,12-75,17)
                          (Valid
                           ;; def=FStar.Algebra.Monoid.fst(75,18-75,30); use=FStar.Algebra.Monoid.fst(75,12-75,17)
                           (ApplyTT (ApplyTT @x1 @x0) @x2))
                          ;; def=FStar.Algebra.Monoid.fst(73,29-73,30); use=FStar.Algebra.Monoid.fst(75,31-75,32)
                          (Valid
                           ;; def=FStar.Algebra.Monoid.fst(73,29-73,30); use=FStar.Algebra.Monoid.fst(75,31-75,32)
                           @x2))
                         ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=FStar.Algebra.Monoid.fst(75,12-75,17)
                         (= (ApplyTT (ApplyTT @x1 @x0) @x2) @x2)))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(75,12-75,17)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(75,12-75,17)
                        (ApplyTT @x3 @x5)))
                      :qid @query.6)))
                   :qid @query.5))))
               :qid @query.3)))
            :qid @query.2))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x1 @x0))
             ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
             (and
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Prims.prop)
                 ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (Prims.pure_post U_zero Prims.unit))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(79,4-80,32)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (or label_4 (HasType @x5 Prims.unit))
                         ;; def=FStar.Algebra.Monoid.fst(78,46-78,65); use=FStar.Algebra.Monoid.fst(79,4-80,32)
                         (or
                          label_5
                          ;; def=FStar.Algebra.Monoid.fst(78,46-78,65); use=FStar.Algebra.Monoid.fst(79,4-80,32)
                          (= (ApplyTT (ApplyTT @x1 @x3) @x0) @x3)))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(79,4-80,32)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(79,4-80,32)
                         (ApplyTT @x4 @x5)))
                       :pattern
                        (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(79,4-80,32)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(79,4-80,32)
                          (ApplyTT @x4 @x5)))
                       :qid @query.10)))
                    ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(79,4-79,10)
                    (and
                     ;; def=FStar.Algebra.Monoid.fst(79,11-79,32); use=FStar.Algebra.Monoid.fst(79,4-79,10)
                     (or
                      label_6
                      ;; def=FStar.Algebra.Monoid.fst(79,11-79,32); use=FStar.Algebra.Monoid.fst(79,4-79,10)
                      (iff
                       ;; def=FStar.Algebra.Monoid.fst(79,12-79,24); use=FStar.Algebra.Monoid.fst(79,4-79,10)
                       (Valid
                        ;; def=FStar.Algebra.Monoid.fst(79,12-79,24); use=FStar.Algebra.Monoid.fst(79,4-79,10)
                        (ApplyTT (ApplyTT @x1 @x3) @x0))
                       ;; def=FStar.Algebra.Monoid.fst(78,30-78,31); use=FStar.Algebra.Monoid.fst(79,30-79,31)
                       (Valid
                        ;; def=FStar.Algebra.Monoid.fst(78,30-78,31); use=FStar.Algebra.Monoid.fst(79,30-79,31)
                        @x3)))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(79,4-79,10)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.unit)
                         ;; def=FStar.Algebra.Monoid.fst(79,11-79,32); use=FStar.Algebra.Monoid.fst(79,4-79,10)
                         (iff
                          ;; def=FStar.Algebra.Monoid.fst(79,12-79,24); use=FStar.Algebra.Monoid.fst(79,4-79,10)
                          (Valid
                           ;; def=FStar.Algebra.Monoid.fst(79,12-79,24); use=FStar.Algebra.Monoid.fst(79,4-79,10)
                           (ApplyTT (ApplyTT @x1 @x3) @x0))
                          ;; def=FStar.Algebra.Monoid.fst(78,30-78,31); use=FStar.Algebra.Monoid.fst(79,30-79,31)
                          (Valid
                           ;; def=FStar.Algebra.Monoid.fst(78,30-78,31); use=FStar.Algebra.Monoid.fst(79,30-79,31)
                           @x3)))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(80,12-80,17)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.unit)
                            ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=FStar.Algebra.Monoid.fst(80,12-80,17)
                            (iff
                             ;; def=FStar.PropositionalExtensionality.fst(41,21-41,33); use=FStar.Algebra.Monoid.fst(80,12-80,17)
                             (iff
                              ;; def=FStar.Algebra.Monoid.fst(80,18-80,30); use=FStar.Algebra.Monoid.fst(80,12-80,17)
                              (Valid
                               ;; def=FStar.Algebra.Monoid.fst(80,18-80,30); use=FStar.Algebra.Monoid.fst(80,12-80,17)
                               (ApplyTT (ApplyTT @x1 @x3) @x0))
                              ;; def=FStar.Algebra.Monoid.fst(78,30-78,31); use=FStar.Algebra.Monoid.fst(80,31-80,32)
                              (Valid
                               ;; def=FStar.Algebra.Monoid.fst(78,30-78,31); use=FStar.Algebra.Monoid.fst(80,31-80,32)
                               @x3))
                             ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=FStar.Algebra.Monoid.fst(80,12-80,17)
                             (= (ApplyTT (ApplyTT @x1 @x3) @x0) @x3)))
                           ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(80,12-80,17)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(80,12-80,17)
                            (ApplyTT @x4 @x6)))
                          :qid @query.12)))
                       :qid @query.11))))
                   :qid @query.9)))
                :qid @query.8))
              ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x1 @x0))
                 ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                 (and
                  (forall ((@x4 Term) (@x5 Term) (@x6 Term))
                   (! (implies
                     (and (HasType @x4 Prims.prop) (HasType @x5 Prims.prop) (HasType @x6 Prims.prop))
                     ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(84,4-85,69)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (or label_7 (HasType @x8 Prims.unit))
                             ;; def=FStar.Algebra.Monoid.fst(83,53-83,105); use=FStar.Algebra.Monoid.fst(84,4-85,69)
                             (or
                              label_8
                              ;; def=FStar.Algebra.Monoid.fst(83,53-83,105); use=FStar.Algebra.Monoid.fst(84,4-85,69)
                              (=
                               (ApplyTT (ApplyTT @x1 (ApplyTT (ApplyTT @x1 @x4) @x5)) @x6)
                               (ApplyTT (ApplyTT @x1 @x4) (ApplyTT (ApplyTT @x1 @x5) @x6)))))
                            ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(84,4-85,69)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(84,4-85,69)
                             (ApplyTT @x7 @x8)))
                           :pattern
                            (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(84,4-85,69)
                             (Valid
                              ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(84,4-85,69)
                              (ApplyTT @x7 @x8)))
                           :qid @query.16)))
                        ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(84,4-84,10)
                        (and
                         ;; def=FStar.Algebra.Monoid.fst(84,11-84,65); use=FStar.Algebra.Monoid.fst(84,4-84,10)
                         (or
                          label_9
                          ;; def=FStar.Algebra.Monoid.fst(84,11-84,65); use=FStar.Algebra.Monoid.fst(84,4-84,10)
                          (iff
                           ;; def=FStar.Algebra.Monoid.fst(84,12-84,34); use=FStar.Algebra.Monoid.fst(84,4-84,10)
                           (Valid
                            ;; def=FStar.Algebra.Monoid.fst(84,12-84,34); use=FStar.Algebra.Monoid.fst(84,4-84,10)
                            (ApplyTT (ApplyTT @x1 (ApplyTT (ApplyTT @x1 @x4) @x5)) @x6))
                           ;; def=FStar.Algebra.Monoid.fst(84,40-84,64); use=FStar.Algebra.Monoid.fst(84,4-84,10)
                           (Valid
                            ;; def=FStar.Algebra.Monoid.fst(84,40-84,64); use=FStar.Algebra.Monoid.fst(84,4-84,10)
                            (ApplyTT (ApplyTT @x1 @x4) (ApplyTT (ApplyTT @x1 @x5) @x6)))))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(84,4-84,10)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 Prims.unit)
                             ;; def=FStar.Algebra.Monoid.fst(84,11-84,65); use=FStar.Algebra.Monoid.fst(84,4-84,10)
                             (iff
                              ;; def=FStar.Algebra.Monoid.fst(84,12-84,34); use=FStar.Algebra.Monoid.fst(84,4-84,10)
                              (Valid
                               ;; def=FStar.Algebra.Monoid.fst(84,12-84,34); use=FStar.Algebra.Monoid.fst(84,4-84,10)
                               (ApplyTT (ApplyTT @x1 (ApplyTT (ApplyTT @x1 @x4) @x5)) @x6))
                              ;; def=FStar.Algebra.Monoid.fst(84,40-84,64); use=FStar.Algebra.Monoid.fst(84,4-84,10)
                              (Valid
                               ;; def=FStar.Algebra.Monoid.fst(84,40-84,64); use=FStar.Algebra.Monoid.fst(84,4-84,10)
                               (ApplyTT (ApplyTT @x1 @x4) (ApplyTT (ApplyTT @x1 @x5) @x6)))))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(85,12-85,17)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 Prims.unit)
                                ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=FStar.Algebra.Monoid.fst(85,12-85,17)
                                (iff
                                 ;; def=FStar.PropositionalExtensionality.fst(41,21-41,33); use=FStar.Algebra.Monoid.fst(85,12-85,17)
                                 (iff
                                  ;; def=FStar.Algebra.Monoid.fst(85,18-85,42); use=FStar.Algebra.Monoid.fst(85,12-85,17)
                                  (Valid
                                   ;; def=FStar.Algebra.Monoid.fst(85,18-85,42); use=FStar.Algebra.Monoid.fst(85,12-85,17)
                                   (ApplyTT (ApplyTT @x1 (ApplyTT (ApplyTT @x1 @x4) @x5)) @x6))
                                  ;; def=FStar.Algebra.Monoid.fst(85,43-85,69); use=FStar.Algebra.Monoid.fst(85,12-85,17)
                                  (Valid
                                   ;; def=FStar.Algebra.Monoid.fst(85,43-85,69); use=FStar.Algebra.Monoid.fst(85,12-85,17)
                                   (ApplyTT (ApplyTT @x1 @x4) (ApplyTT (ApplyTT @x1 @x5) @x6))))
                                 ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=FStar.Algebra.Monoid.fst(85,12-85,17)
                                 (=
                                  (ApplyTT (ApplyTT @x1 (ApplyTT (ApplyTT @x1 @x4) @x5)) @x6)
                                  (ApplyTT (ApplyTT @x1 @x4) (ApplyTT (ApplyTT @x1 @x5) @x6)))))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(85,12-85,17)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(85,12-85,17)
                                (ApplyTT @x7 @x9)))
                              :qid @query.18)))
                           :qid @query.17))))
                       :qid @query.15)))
                    :qid @query.14))
                  ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x1))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(88,2-88,14)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.unit)
                         ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Algebra.Monoid.fst(88,2-88,14)
                         (forall ((@x6 Term))
                          (! (implies
                            (HasType @x6 Prims.prop)
                            ;; def=FStar.Algebra.Monoid.fst(78,46-78,65); use=FStar.Algebra.Monoid.fst(88,2-88,14)
                            (= (ApplyTT (ApplyTT @x1 @x6) @x0) @x6))
                           :qid @query.21)))
                        ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(89,2-89,8)
                        (and
                         ;; def=FStar.Algebra.Monoid.fst(89,9-89,44); use=FStar.Algebra.Monoid.fst(89,2-89,8)
                         (or
                          label_10
                          ;; def=FStar.Algebra.Monoid.fst(89,9-89,44); use=FStar.Algebra.Monoid.fst(89,2-89,8)
                          (Valid
                           ;; def=FStar.Algebra.Monoid.fst(89,9-89,44); use=FStar.Algebra.Monoid.fst(89,2-89,8)
                           (FStar.Algebra.Monoid.right_unitality_lemma U_zero Prims.prop @x0 @x1)))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(89,2-89,8)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.unit)
                             ;; def=FStar.Algebra.Monoid.fst(89,9-89,44); use=FStar.Algebra.Monoid.fst(89,2-89,8)
                             (Valid
                              ;; def=FStar.Algebra.Monoid.fst(89,9-89,44); use=FStar.Algebra.Monoid.fst(89,2-89,8)
                              (FStar.Algebra.Monoid.right_unitality_lemma U_zero Prims.prop @x0 @x1)))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(90,2-90,14)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.unit)
                                ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Algebra.Monoid.fst(90,2-90,14)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (HasType @x8 Prims.prop)
                                   ;; def=FStar.Algebra.Monoid.fst(73,45-73,64); use=FStar.Algebra.Monoid.fst(90,2-90,14)
                                   (= (ApplyTT (ApplyTT @x1 @x0) @x8) @x8))
                                  :qid @query.24)))
                               ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(91,2-91,8)
                               (and
                                ;; def=FStar.Algebra.Monoid.fst(91,9-91,43); use=FStar.Algebra.Monoid.fst(91,2-91,8)
                                (or
                                 label_11
                                 ;; def=FStar.Algebra.Monoid.fst(91,9-91,43); use=FStar.Algebra.Monoid.fst(91,2-91,8)
                                 (Valid
                                  ;; def=FStar.Algebra.Monoid.fst(91,9-91,43); use=FStar.Algebra.Monoid.fst(91,2-91,8)
                                  (FStar.Algebra.Monoid.left_unitality_lemma
                                   U_zero
                                   Prims.prop
                                   @x0
                                   @x1)))
                                ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(91,2-91,8)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType @x8 Prims.unit)
                                    ;; def=FStar.Algebra.Monoid.fst(91,9-91,43); use=FStar.Algebra.Monoid.fst(91,2-91,8)
                                    (Valid
                                     ;; def=FStar.Algebra.Monoid.fst(91,9-91,43); use=FStar.Algebra.Monoid.fst(91,2-91,8)
                                     (FStar.Algebra.Monoid.left_unitality_lemma
                                      U_zero
                                      Prims.prop
                                      @x0
                                      @x1)))
                                   ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(92,2-92,16)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (and
                                       (HasType @x9 Prims.unit)
                                       ;; def=FStar.Classical.fsti(252,12-252,56); use=FStar.Algebra.Monoid.fst(92,2-92,16)
                                       (forall ((@x10 Term) (@x11 Term) (@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType @x10 Prims.prop)
                                           (HasType @x11 Prims.prop)
                                           (HasType @x12 Prims.prop))
                                          ;; def=FStar.Algebra.Monoid.fst(83,53-83,105); use=FStar.Algebra.Monoid.fst(92,2-92,16)
                                          (=
                                           (ApplyTT
                                            (ApplyTT @x1 (ApplyTT (ApplyTT @x1 @x10) @x11))
                                            @x12)
                                           (ApplyTT
                                            (ApplyTT @x1 @x10)
                                            (ApplyTT (ApplyTT @x1 @x11) @x12))))
                                         :qid @query.27)))
                                      ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(93,2-93,8)
                                      (and
                                       ;; def=FStar.Algebra.Monoid.fst(93,9-93,40); use=FStar.Algebra.Monoid.fst(93,2-93,8)
                                       (or
                                        label_12
                                        ;; def=FStar.Algebra.Monoid.fst(93,9-93,40); use=FStar.Algebra.Monoid.fst(93,2-93,8)
                                        (Valid
                                         ;; def=FStar.Algebra.Monoid.fst(93,9-93,40); use=FStar.Algebra.Monoid.fst(93,2-93,8)
                                         (FStar.Algebra.Monoid.associativity_lemma
                                          U_zero
                                          Prims.prop
                                          @x1)))
                                       ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(93,2-93,8)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType @x10 Prims.unit)
                                           ;; def=FStar.Algebra.Monoid.fst(93,9-93,40); use=FStar.Algebra.Monoid.fst(93,2-93,8)
                                           (Valid
                                            ;; def=FStar.Algebra.Monoid.fst(93,9-93,40); use=FStar.Algebra.Monoid.fst(93,2-93,8)
                                            (FStar.Algebra.Monoid.associativity_lemma
                                             U_zero
                                             Prims.prop
                                             @x1)))
                                          ;; def=FStar.Algebra.Monoid.fst(51,14-51,109); use=FStar.Algebra.Monoid.fst(94,2-94,14)
                                          (and
                                           ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(94,2-94,14)
                                           (or
                                            label_13
                                            ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(94,2-94,14)
                                            (Valid
                                             ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(94,2-94,14)
                                             (FStar.Algebra.Monoid.right_unitality_lemma
                                              U_zero
                                              Prims.prop
                                              @x0
                                              @x1)))
                                           ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(94,2-94,14)
                                           (or
                                            label_14
                                            ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(94,2-94,14)
                                            (Valid
                                             ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(94,2-94,14)
                                             (FStar.Algebra.Monoid.left_unitality_lemma
                                              U_zero
                                              Prims.prop
                                              @x0
                                              @x1)))
                                           ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(94,2-94,14)
                                           (or
                                            label_15
                                            ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(94,2-94,14)
                                            (Valid
                                             ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(94,2-94,14)
                                             (FStar.Algebra.Monoid.associativity_lemma
                                              U_zero
                                              Prims.prop
                                              @x1)))))
                                         :qid @query.28))))
                                     :qid @query.26)))
                                  :qid @query.25))))
                              :qid @query.23)))
                           :qid @query.22))))
                       :qid @query.20)))
                    :qid @query.19))))
                :qid @query.13))))
            :qid @query.7))))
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

; QUERY ID: (FStar.Algebra.Monoid.conjunction_monoid, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_or (Term Term) Term)
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; function token typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; free var typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
; free var typing
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! ;; def=Prims.fst(181,11-181,15); use=Prims.fst(181,11-181,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
     (HasType (Prims.l_or @x0 @x1) Prims.prop))
    :pattern ((Prims.l_or @x0 @x1))
    :qid typing_Prims.l_or))
  :named typing_Prims.l_or))
(push) ;; push{1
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

(declare-fun Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(101,39-101,64); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d))
  :named refinement_kinding_Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(101,39-101,64); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=FStar.Algebra.Monoid.fst(101,45-101,64); use=Prims.fst(422,7-422,10)
           (= (ApplyTT (ApplyTT @x2 @x3) @x4) @x4))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d))
  :named refinement_interpretation_Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d))
; haseq for Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(101,39-101,64); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x0 @x1 @x2))))
    :qid haseqTm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d))
  :named haseqTm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d))
; p: prop -> Lemma (ensures b b p == p)
(declare-fun Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 (Term Term) Term)
; kinding_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(101,31-101,64); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3))
  :named kinding_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(101,31-101,64); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x2 @x3)))
    :qid FStar.Algebra.Monoid_pre_typing_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3))
  :named FStar.Algebra.Monoid_pre_typing_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3))
; interpretation_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(101,31-101,64); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x1 @x2))
     (and
      ;; def=FStar.Algebra.Monoid.fst(101,31-101,64); use=Prims.fst(422,7-422,10)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.prop)
         (HasType (ApplyTT @x0 @x3) (Tm_refine_5408e6d8e0c1f93f5a74b3cce86fa90d @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x1 @x2)))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3))
(declare-fun Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(106,40-106,65); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_012bcd968e4f958cde3ef315e32c8ae5))
  :named refinement_kinding_Tm_refine_012bcd968e4f958cde3ef315e32c8ae5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(106,40-106,65); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=FStar.Algebra.Monoid.fst(106,46-106,65); use=Prims.fst(422,7-422,10)
           (= (ApplyTT (ApplyTT @x2 @x3) @x4) @x3))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_012bcd968e4f958cde3ef315e32c8ae5.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_012bcd968e4f958cde3ef315e32c8ae5))
  :named refinement_interpretation_Tm_refine_012bcd968e4f958cde3ef315e32c8ae5))
; haseq for Tm_refine_012bcd968e4f958cde3ef315e32c8ae5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(106,40-106,65); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x0 @x1 @x2))))
    :qid haseqTm_refine_012bcd968e4f958cde3ef315e32c8ae5))
  :named haseqTm_refine_012bcd968e4f958cde3ef315e32c8ae5))
; p: prop -> Lemma (ensures b p b == p)
(declare-fun Tm_arrow_0977ec2e8740991028bb87c50bad269a (Term Term) Term)
; kinding_Tm_arrow_0977ec2e8740991028bb87c50bad269a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(106,32-106,65); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_0977ec2e8740991028bb87c50bad269a))
  :named kinding_Tm_arrow_0977ec2e8740991028bb87c50bad269a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(106,32-106,65); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x2 @x3)))
    :qid FStar.Algebra.Monoid_pre_typing_Tm_arrow_0977ec2e8740991028bb87c50bad269a))
  :named FStar.Algebra.Monoid_pre_typing_Tm_arrow_0977ec2e8740991028bb87c50bad269a))
; interpretation_Tm_arrow_0977ec2e8740991028bb87c50bad269a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(106,32-106,65); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x1 @x2))
     (and
      ;; def=FStar.Algebra.Monoid.fst(106,32-106,65); use=Prims.fst(422,7-422,10)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.prop)
         (HasType (ApplyTT @x0 @x3) (Tm_refine_012bcd968e4f958cde3ef315e32c8ae5 @x1 @x3 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0977ec2e8740991028bb87c50bad269a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x1 @x2)))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0977ec2e8740991028bb87c50bad269a))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_0977ec2e8740991028bb87c50bad269a))
(declare-fun Tm_refine_bc7da5704acd37a40f84289399f6cbf8 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(111,47-111,105); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bc7da5704acd37a40f84289399f6cbf8))
  :named refinement_kinding_Tm_refine_bc7da5704acd37a40f84289399f6cbf8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(111,47-111,105); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.Algebra.Monoid.fst(111,53-111,105); use=Prims.fst(422,7-422,10)
           (=
            (ApplyTT (ApplyTT @x2 (ApplyTT (ApplyTT @x2 @x3) @x4)) @x5)
            (ApplyTT (ApplyTT @x2 @x3) (ApplyTT (ApplyTT @x2 @x4) @x5))))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_bc7da5704acd37a40f84289399f6cbf8.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_bc7da5704acd37a40f84289399f6cbf8))
  :named refinement_interpretation_Tm_refine_bc7da5704acd37a40f84289399f6cbf8))
; haseq for Tm_refine_bc7da5704acd37a40f84289399f6cbf8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(111,47-111,105); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_bc7da5704acd37a40f84289399f6cbf8))
  :named haseqTm_refine_bc7da5704acd37a40f84289399f6cbf8))
; p1: prop -> p2: prop -> p3: prop -> Lemma (ensures b (b p1 p2) p3 == b p1 (b p2 p3))
(declare-fun Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 (Term) Term)
; kinding_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(111,39-111,105); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7))
  :named kinding_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(111,39-111,105); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x2)))
    :qid FStar.Algebra.Monoid_pre_typing_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7))
  :named FStar.Algebra.Monoid_pre_typing_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7))
; interpretation_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(111,39-111,105); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x1))
     (and
      ;; def=FStar.Algebra.Monoid.fst(111,39-111,105); use=Prims.fst(422,7-422,10)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x2 Prims.prop) (HasType @x3 Prims.prop) (HasType @x4 Prims.prop))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Tm_refine_bc7da5704acd37a40f84289399f6cbf8 @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.Monoid.fst(111,39-111,105); use=Prims.fst(422,7-422,10)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.prop) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7.2))
      ;; def=FStar.Algebra.Monoid.fst(111,39-111,105); use=Prims.fst(422,7-422,10)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 Prims.prop) (HasType @x3 Prims.prop))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x1)))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_0370bc77210f649ea6926f51d37cd9c7))

(declare-fun Tm_abs_ddb88df5ee4a7154feb950cac7545c82 () Term)
; typing_Tm_abs_ddb88df5ee4a7154feb950cac7545c82
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_ddb88df5ee4a7154feb950cac7545c82 Tm_arrow_ff675e7e03481b1254271b87c64a15e2)
  :named typing_Tm_abs_ddb88df5ee4a7154feb950cac7545c82))
; interpretation_Tm_abs_ddb88df5ee4a7154feb950cac7545c82
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(99,33-99,39); use=FStar.Algebra.Monoid.fst(99,33-99,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Tm_abs_ddb88df5ee4a7154feb950cac7545c82 @x0) @x1) (Prims.l_or @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_ddb88df5ee4a7154feb950cac7545c82 @x0) @x1))
    :qid interpretation_Tm_abs_ddb88df5ee4a7154feb950cac7545c82))
  :named interpretation_Tm_abs_ddb88df5ee4a7154feb950cac7545c82))
; Encoding query formula : forall (b: Prims.prop).
;   FStar.Pervasives.singleton Prims.l_False == b ==>
;   (forall (b: (p: Prims.prop -> q: Prims.prop -> Prims.prop)).
;       (fun p q -> p \/ q <: Prims.prop) == b ==>
;       (forall (p: Prims.prop).
;           (* - Could not prove post-condition *)
;           forall (p: Prims.pure_post Prims.unit).
;             (forall (pure_result: Prims.unit). b b p == p ==> p pure_result) ==>
;             (b b p <==> p) /\
;             (forall (pure_result: Prims.unit).
;                 (b b p <==> p) ==>
;                 (forall (pure_result: Prims.unit).
;                     ((b b p <==> p) <==> b b p == p) ==> p pure_result))) /\
;       (forall (any_result: (p: Prims.prop -> FStar.Pervasives.Lemma (ensures b b p == p))).
;           (forall (p: Prims.prop).
;               (* - Could not prove post-condition *)
;               forall (p: Prims.pure_post Prims.unit).
;                 (forall (pure_result: Prims.unit). b p b == p ==> p pure_result) ==>
;                 (b p b <==> p) /\
;                 (forall (pure_result: Prims.unit).
;                     (b p b <==> p) ==>
;                     (forall (pure_result: Prims.unit).
;                         ((b p b <==> p) <==> b p b == p) ==> p pure_result))) /\
;           (forall (any_result: (p: Prims.prop -> FStar.Pervasives.Lemma (ensures b p b == p))).
;               (forall (p1: Prims.prop) (p2: Prims.prop) (p3: Prims.prop).
;                   (* - Could not prove post-condition *)
;                   forall (p: Prims.pure_post Prims.unit).
;                     (forall (pure_result: Prims.unit).
;                         b (b p1 p2) p3 == b p1 (b p2 p3) ==> p pure_result) ==>
;                     (b (b p1 p2) p3 <==> b p1 (b p2 p3)) /\
;                     (forall (pure_result: Prims.unit).
;                         (b (b p1 p2) p3 <==> b p1 (b p2 p3)) ==>
;                         (forall (pure_result: Prims.unit).
;                             ((b (b p1 p2) p3 <==> b p1 (b p2 p3)) <==>
;                               b (b p1 p2) p3 == b p1 (b p2 p3)) ==>
;                             p pure_result))) /\
;               (forall (any_result:
;                   (p1: Prims.prop -> p2: Prims.prop -> p3: Prims.prop
;                       -> FStar.Pervasives.Lemma (ensures b (b p1 p2) p3 == b p1 (b p2 p3))))
;                   (pure_result: Prims.unit).
;                   (forall (x: Prims.prop). b x b == x) ==>
;                   FStar.Algebra.Monoid.right_unitality_lemma Prims.prop b b /\
;                   (forall (pure_result: Prims.unit).
;                       FStar.Algebra.Monoid.right_unitality_lemma Prims.prop b b ==>
;                       (forall (pure_result: Prims.unit).
;                           (forall (x: Prims.prop). b b x == x) ==>
;                           FStar.Algebra.Monoid.left_unitality_lemma Prims.prop b b /\
;                           (forall (pure_result: Prims.unit).
;                               FStar.Algebra.Monoid.left_unitality_lemma Prims.prop b b ==>
;                               (forall (pure_result: Prims.unit).
;                                   (forall (x: Prims.prop) (y: Prims.prop) (z: Prims.prop).
;                                       b (b x y) z == b x (b y z)) ==>
;                                   FStar.Algebra.Monoid.associativity_lemma Prims.prop b /\
;                                   (forall (pure_result: Prims.unit).
;                                       FStar.Algebra.Monoid.associativity_lemma Prims.prop b ==>
;                                       FStar.Algebra.Monoid.right_unitality_lemma Prims.prop b b /\
;                                       FStar.Algebra.Monoid.left_unitality_lemma Prims.prop b b /\
;                                       FStar.Algebra.Monoid.associativity_lemma Prims.prop b)))))))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let disjunction_monoid’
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
   ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Prims.prop)
       ;; def=FStar.Algebra.Monoid.fst(98,6-98,32); use=FStar.Algebra.Monoid.fst(98,6-98,32)
       (= (FStar.Pervasives.singleton U_zero Prims.prop Prims.l_False) @x0))
      ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_ff675e7e03481b1254271b87c64a15e2)
          ;; def=FStar.Algebra.Monoid.fst(99,6-99,39); use=FStar.Algebra.Monoid.fst(99,6-99,39)
          (= Tm_abs_ddb88df5ee4a7154feb950cac7545c82 @x1))
         ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
         (and
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.prop)
             ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(102,4-103,32)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (or label_1 (HasType @x4 Prims.unit))
                     ;; def=FStar.Algebra.Monoid.fst(101,45-101,64); use=FStar.Algebra.Monoid.fst(102,4-103,32)
                     (or
                      label_2
                      ;; def=FStar.Algebra.Monoid.fst(101,45-101,64); use=FStar.Algebra.Monoid.fst(102,4-103,32)
                      (= (ApplyTT (ApplyTT @x1 @x0) @x2) @x2)))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(102,4-103,32)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(102,4-103,32)
                     (ApplyTT @x3 @x4)))
                   :pattern
                    (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(102,4-103,32)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(102,4-103,32)
                      (ApplyTT @x3 @x4)))
                   :qid @query.4)))
                ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(102,4-102,10)
                (and
                 ;; def=FStar.Algebra.Monoid.fst(102,11-102,32); use=FStar.Algebra.Monoid.fst(102,4-102,10)
                 (or
                  label_3
                  ;; def=FStar.Algebra.Monoid.fst(102,11-102,32); use=FStar.Algebra.Monoid.fst(102,4-102,10)
                  (iff
                   ;; def=FStar.Algebra.Monoid.fst(102,12-102,24); use=FStar.Algebra.Monoid.fst(102,4-102,10)
                   (Valid
                    ;; def=FStar.Algebra.Monoid.fst(102,12-102,24); use=FStar.Algebra.Monoid.fst(102,4-102,10)
                    (ApplyTT (ApplyTT @x1 @x0) @x2))
                   ;; def=FStar.Algebra.Monoid.fst(101,29-101,30); use=FStar.Algebra.Monoid.fst(102,30-102,31)
                   (Valid
                    ;; def=FStar.Algebra.Monoid.fst(101,29-101,30); use=FStar.Algebra.Monoid.fst(102,30-102,31)
                    @x2)))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(102,4-102,10)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.unit)
                     ;; def=FStar.Algebra.Monoid.fst(102,11-102,32); use=FStar.Algebra.Monoid.fst(102,4-102,10)
                     (iff
                      ;; def=FStar.Algebra.Monoid.fst(102,12-102,24); use=FStar.Algebra.Monoid.fst(102,4-102,10)
                      (Valid
                       ;; def=FStar.Algebra.Monoid.fst(102,12-102,24); use=FStar.Algebra.Monoid.fst(102,4-102,10)
                       (ApplyTT (ApplyTT @x1 @x0) @x2))
                      ;; def=FStar.Algebra.Monoid.fst(101,29-101,30); use=FStar.Algebra.Monoid.fst(102,30-102,31)
                      (Valid
                       ;; def=FStar.Algebra.Monoid.fst(101,29-101,30); use=FStar.Algebra.Monoid.fst(102,30-102,31)
                       @x2)))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(103,12-103,17)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 Prims.unit)
                        ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=FStar.Algebra.Monoid.fst(103,12-103,17)
                        (iff
                         ;; def=FStar.PropositionalExtensionality.fst(41,21-41,33); use=FStar.Algebra.Monoid.fst(103,12-103,17)
                         (iff
                          ;; def=FStar.Algebra.Monoid.fst(103,18-103,30); use=FStar.Algebra.Monoid.fst(103,12-103,17)
                          (Valid
                           ;; def=FStar.Algebra.Monoid.fst(103,18-103,30); use=FStar.Algebra.Monoid.fst(103,12-103,17)
                           (ApplyTT (ApplyTT @x1 @x0) @x2))
                          ;; def=FStar.Algebra.Monoid.fst(101,29-101,30); use=FStar.Algebra.Monoid.fst(103,31-103,32)
                          (Valid
                           ;; def=FStar.Algebra.Monoid.fst(101,29-101,30); use=FStar.Algebra.Monoid.fst(103,31-103,32)
                           @x2))
                         ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=FStar.Algebra.Monoid.fst(103,12-103,17)
                         (= (ApplyTT (ApplyTT @x1 @x0) @x2) @x2)))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(103,12-103,17)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(103,12-103,17)
                        (ApplyTT @x3 @x5)))
                      :qid @query.6)))
                   :qid @query.5))))
               :qid @query.3)))
            :qid @query.2))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Tm_arrow_7b50d09198359ad57b1a7e3125ca68b3 @x1 @x0))
             ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
             (and
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Prims.prop)
                 ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (Prims.pure_post U_zero Prims.unit))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(107,4-108,32)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (or label_4 (HasType @x5 Prims.unit))
                         ;; def=FStar.Algebra.Monoid.fst(106,46-106,65); use=FStar.Algebra.Monoid.fst(107,4-108,32)
                         (or
                          label_5
                          ;; def=FStar.Algebra.Monoid.fst(106,46-106,65); use=FStar.Algebra.Monoid.fst(107,4-108,32)
                          (= (ApplyTT (ApplyTT @x1 @x3) @x0) @x3)))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(107,4-108,32)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(107,4-108,32)
                         (ApplyTT @x4 @x5)))
                       :pattern
                        (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(107,4-108,32)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(107,4-108,32)
                          (ApplyTT @x4 @x5)))
                       :qid @query.10)))
                    ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(107,4-107,10)
                    (and
                     ;; def=FStar.Algebra.Monoid.fst(107,11-107,32); use=FStar.Algebra.Monoid.fst(107,4-107,10)
                     (or
                      label_6
                      ;; def=FStar.Algebra.Monoid.fst(107,11-107,32); use=FStar.Algebra.Monoid.fst(107,4-107,10)
                      (iff
                       ;; def=FStar.Algebra.Monoid.fst(107,12-107,24); use=FStar.Algebra.Monoid.fst(107,4-107,10)
                       (Valid
                        ;; def=FStar.Algebra.Monoid.fst(107,12-107,24); use=FStar.Algebra.Monoid.fst(107,4-107,10)
                        (ApplyTT (ApplyTT @x1 @x3) @x0))
                       ;; def=FStar.Algebra.Monoid.fst(106,30-106,31); use=FStar.Algebra.Monoid.fst(107,30-107,31)
                       (Valid
                        ;; def=FStar.Algebra.Monoid.fst(106,30-106,31); use=FStar.Algebra.Monoid.fst(107,30-107,31)
                        @x3)))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(107,4-107,10)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.unit)
                         ;; def=FStar.Algebra.Monoid.fst(107,11-107,32); use=FStar.Algebra.Monoid.fst(107,4-107,10)
                         (iff
                          ;; def=FStar.Algebra.Monoid.fst(107,12-107,24); use=FStar.Algebra.Monoid.fst(107,4-107,10)
                          (Valid
                           ;; def=FStar.Algebra.Monoid.fst(107,12-107,24); use=FStar.Algebra.Monoid.fst(107,4-107,10)
                           (ApplyTT (ApplyTT @x1 @x3) @x0))
                          ;; def=FStar.Algebra.Monoid.fst(106,30-106,31); use=FStar.Algebra.Monoid.fst(107,30-107,31)
                          (Valid
                           ;; def=FStar.Algebra.Monoid.fst(106,30-106,31); use=FStar.Algebra.Monoid.fst(107,30-107,31)
                           @x3)))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(108,12-108,17)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.unit)
                            ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=FStar.Algebra.Monoid.fst(108,12-108,17)
                            (iff
                             ;; def=FStar.PropositionalExtensionality.fst(41,21-41,33); use=FStar.Algebra.Monoid.fst(108,12-108,17)
                             (iff
                              ;; def=FStar.Algebra.Monoid.fst(108,18-108,30); use=FStar.Algebra.Monoid.fst(108,12-108,17)
                              (Valid
                               ;; def=FStar.Algebra.Monoid.fst(108,18-108,30); use=FStar.Algebra.Monoid.fst(108,12-108,17)
                               (ApplyTT (ApplyTT @x1 @x3) @x0))
                              ;; def=FStar.Algebra.Monoid.fst(106,30-106,31); use=FStar.Algebra.Monoid.fst(108,31-108,32)
                              (Valid
                               ;; def=FStar.Algebra.Monoid.fst(106,30-106,31); use=FStar.Algebra.Monoid.fst(108,31-108,32)
                               @x3))
                             ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=FStar.Algebra.Monoid.fst(108,12-108,17)
                             (= (ApplyTT (ApplyTT @x1 @x3) @x0) @x3)))
                           ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(108,12-108,17)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(108,12-108,17)
                            (ApplyTT @x4 @x6)))
                          :qid @query.12)))
                       :qid @query.11))))
                   :qid @query.9)))
                :qid @query.8))
              ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (Tm_arrow_0977ec2e8740991028bb87c50bad269a @x1 @x0))
                 ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                 (and
                  (forall ((@x4 Term) (@x5 Term) (@x6 Term))
                   (! (implies
                     (and (HasType @x4 Prims.prop) (HasType @x5 Prims.prop) (HasType @x6 Prims.prop))
                     ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(112,4-113,69)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (or label_7 (HasType @x8 Prims.unit))
                             ;; def=FStar.Algebra.Monoid.fst(111,53-111,105); use=FStar.Algebra.Monoid.fst(112,4-113,69)
                             (or
                              label_8
                              ;; def=FStar.Algebra.Monoid.fst(111,53-111,105); use=FStar.Algebra.Monoid.fst(112,4-113,69)
                              (=
                               (ApplyTT (ApplyTT @x1 (ApplyTT (ApplyTT @x1 @x4) @x5)) @x6)
                               (ApplyTT (ApplyTT @x1 @x4) (ApplyTT (ApplyTT @x1 @x5) @x6)))))
                            ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(112,4-113,69)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(112,4-113,69)
                             (ApplyTT @x7 @x8)))
                           :pattern
                            (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(112,4-113,69)
                             (Valid
                              ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(112,4-113,69)
                              (ApplyTT @x7 @x8)))
                           :qid @query.16)))
                        ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(112,4-112,10)
                        (and
                         ;; def=FStar.Algebra.Monoid.fst(112,11-112,65); use=FStar.Algebra.Monoid.fst(112,4-112,10)
                         (or
                          label_9
                          ;; def=FStar.Algebra.Monoid.fst(112,11-112,65); use=FStar.Algebra.Monoid.fst(112,4-112,10)
                          (iff
                           ;; def=FStar.Algebra.Monoid.fst(112,12-112,34); use=FStar.Algebra.Monoid.fst(112,4-112,10)
                           (Valid
                            ;; def=FStar.Algebra.Monoid.fst(112,12-112,34); use=FStar.Algebra.Monoid.fst(112,4-112,10)
                            (ApplyTT (ApplyTT @x1 (ApplyTT (ApplyTT @x1 @x4) @x5)) @x6))
                           ;; def=FStar.Algebra.Monoid.fst(112,40-112,64); use=FStar.Algebra.Monoid.fst(112,4-112,10)
                           (Valid
                            ;; def=FStar.Algebra.Monoid.fst(112,40-112,64); use=FStar.Algebra.Monoid.fst(112,4-112,10)
                            (ApplyTT (ApplyTT @x1 @x4) (ApplyTT (ApplyTT @x1 @x5) @x6)))))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(112,4-112,10)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 Prims.unit)
                             ;; def=FStar.Algebra.Monoid.fst(112,11-112,65); use=FStar.Algebra.Monoid.fst(112,4-112,10)
                             (iff
                              ;; def=FStar.Algebra.Monoid.fst(112,12-112,34); use=FStar.Algebra.Monoid.fst(112,4-112,10)
                              (Valid
                               ;; def=FStar.Algebra.Monoid.fst(112,12-112,34); use=FStar.Algebra.Monoid.fst(112,4-112,10)
                               (ApplyTT (ApplyTT @x1 (ApplyTT (ApplyTT @x1 @x4) @x5)) @x6))
                              ;; def=FStar.Algebra.Monoid.fst(112,40-112,64); use=FStar.Algebra.Monoid.fst(112,4-112,10)
                              (Valid
                               ;; def=FStar.Algebra.Monoid.fst(112,40-112,64); use=FStar.Algebra.Monoid.fst(112,4-112,10)
                               (ApplyTT (ApplyTT @x1 @x4) (ApplyTT (ApplyTT @x1 @x5) @x6)))))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(113,12-113,17)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 Prims.unit)
                                ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=FStar.Algebra.Monoid.fst(113,12-113,17)
                                (iff
                                 ;; def=FStar.PropositionalExtensionality.fst(41,21-41,33); use=FStar.Algebra.Monoid.fst(113,12-113,17)
                                 (iff
                                  ;; def=FStar.Algebra.Monoid.fst(113,18-113,42); use=FStar.Algebra.Monoid.fst(113,12-113,17)
                                  (Valid
                                   ;; def=FStar.Algebra.Monoid.fst(113,18-113,42); use=FStar.Algebra.Monoid.fst(113,12-113,17)
                                   (ApplyTT (ApplyTT @x1 (ApplyTT (ApplyTT @x1 @x4) @x5)) @x6))
                                  ;; def=FStar.Algebra.Monoid.fst(113,43-113,69); use=FStar.Algebra.Monoid.fst(113,12-113,17)
                                  (Valid
                                   ;; def=FStar.Algebra.Monoid.fst(113,43-113,69); use=FStar.Algebra.Monoid.fst(113,12-113,17)
                                   (ApplyTT (ApplyTT @x1 @x4) (ApplyTT (ApplyTT @x1 @x5) @x6))))
                                 ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=FStar.Algebra.Monoid.fst(113,12-113,17)
                                 (=
                                  (ApplyTT (ApplyTT @x1 (ApplyTT (ApplyTT @x1 @x4) @x5)) @x6)
                                  (ApplyTT (ApplyTT @x1 @x4) (ApplyTT (ApplyTT @x1 @x5) @x6)))))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(113,12-113,17)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(113,12-113,17)
                                (ApplyTT @x7 @x9)))
                              :qid @query.18)))
                           :qid @query.17))))
                       :qid @query.15)))
                    :qid @query.14))
                  ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 (Tm_arrow_0370bc77210f649ea6926f51d37cd9c7 @x1))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(116,2-116,14)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.unit)
                         ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Algebra.Monoid.fst(116,2-116,14)
                         (forall ((@x6 Term))
                          (! (implies
                            (HasType @x6 Prims.prop)
                            ;; def=FStar.Algebra.Monoid.fst(106,46-106,65); use=FStar.Algebra.Monoid.fst(116,2-116,14)
                            (= (ApplyTT (ApplyTT @x1 @x6) @x0) @x6))
                           :qid @query.21)))
                        ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(117,2-117,8)
                        (and
                         ;; def=FStar.Algebra.Monoid.fst(117,9-117,44); use=FStar.Algebra.Monoid.fst(117,2-117,8)
                         (or
                          label_10
                          ;; def=FStar.Algebra.Monoid.fst(117,9-117,44); use=FStar.Algebra.Monoid.fst(117,2-117,8)
                          (Valid
                           ;; def=FStar.Algebra.Monoid.fst(117,9-117,44); use=FStar.Algebra.Monoid.fst(117,2-117,8)
                           (FStar.Algebra.Monoid.right_unitality_lemma U_zero Prims.prop @x0 @x1)))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(117,2-117,8)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.unit)
                             ;; def=FStar.Algebra.Monoid.fst(117,9-117,44); use=FStar.Algebra.Monoid.fst(117,2-117,8)
                             (Valid
                              ;; def=FStar.Algebra.Monoid.fst(117,9-117,44); use=FStar.Algebra.Monoid.fst(117,2-117,8)
                              (FStar.Algebra.Monoid.right_unitality_lemma U_zero Prims.prop @x0 @x1)))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(118,2-118,14)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.unit)
                                ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Algebra.Monoid.fst(118,2-118,14)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (HasType @x8 Prims.prop)
                                   ;; def=FStar.Algebra.Monoid.fst(101,45-101,64); use=FStar.Algebra.Monoid.fst(118,2-118,14)
                                   (= (ApplyTT (ApplyTT @x1 @x0) @x8) @x8))
                                  :qid @query.24)))
                               ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(119,2-119,8)
                               (and
                                ;; def=FStar.Algebra.Monoid.fst(119,9-119,43); use=FStar.Algebra.Monoid.fst(119,2-119,8)
                                (or
                                 label_11
                                 ;; def=FStar.Algebra.Monoid.fst(119,9-119,43); use=FStar.Algebra.Monoid.fst(119,2-119,8)
                                 (Valid
                                  ;; def=FStar.Algebra.Monoid.fst(119,9-119,43); use=FStar.Algebra.Monoid.fst(119,2-119,8)
                                  (FStar.Algebra.Monoid.left_unitality_lemma
                                   U_zero
                                   Prims.prop
                                   @x0
                                   @x1)))
                                ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(119,2-119,8)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType @x8 Prims.unit)
                                    ;; def=FStar.Algebra.Monoid.fst(119,9-119,43); use=FStar.Algebra.Monoid.fst(119,2-119,8)
                                    (Valid
                                     ;; def=FStar.Algebra.Monoid.fst(119,9-119,43); use=FStar.Algebra.Monoid.fst(119,2-119,8)
                                     (FStar.Algebra.Monoid.left_unitality_lemma
                                      U_zero
                                      Prims.prop
                                      @x0
                                      @x1)))
                                   ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(120,2-120,16)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (and
                                       (HasType @x9 Prims.unit)
                                       ;; def=FStar.Classical.fsti(252,12-252,56); use=FStar.Algebra.Monoid.fst(120,2-120,16)
                                       (forall ((@x10 Term) (@x11 Term) (@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType @x10 Prims.prop)
                                           (HasType @x11 Prims.prop)
                                           (HasType @x12 Prims.prop))
                                          ;; def=FStar.Algebra.Monoid.fst(111,53-111,105); use=FStar.Algebra.Monoid.fst(120,2-120,16)
                                          (=
                                           (ApplyTT
                                            (ApplyTT @x1 (ApplyTT (ApplyTT @x1 @x10) @x11))
                                            @x12)
                                           (ApplyTT
                                            (ApplyTT @x1 @x10)
                                            (ApplyTT (ApplyTT @x1 @x11) @x12))))
                                         :qid @query.27)))
                                      ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(121,2-121,8)
                                      (and
                                       ;; def=FStar.Algebra.Monoid.fst(121,9-121,40); use=FStar.Algebra.Monoid.fst(121,2-121,8)
                                       (or
                                        label_12
                                        ;; def=FStar.Algebra.Monoid.fst(121,9-121,40); use=FStar.Algebra.Monoid.fst(121,2-121,8)
                                        (Valid
                                         ;; def=FStar.Algebra.Monoid.fst(121,9-121,40); use=FStar.Algebra.Monoid.fst(121,2-121,8)
                                         (FStar.Algebra.Monoid.associativity_lemma
                                          U_zero
                                          Prims.prop
                                          @x1)))
                                       ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(121,2-121,8)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType @x10 Prims.unit)
                                           ;; def=FStar.Algebra.Monoid.fst(121,9-121,40); use=FStar.Algebra.Monoid.fst(121,2-121,8)
                                           (Valid
                                            ;; def=FStar.Algebra.Monoid.fst(121,9-121,40); use=FStar.Algebra.Monoid.fst(121,2-121,8)
                                            (FStar.Algebra.Monoid.associativity_lemma
                                             U_zero
                                             Prims.prop
                                             @x1)))
                                          ;; def=FStar.Algebra.Monoid.fst(51,14-51,109); use=FStar.Algebra.Monoid.fst(122,2-122,14)
                                          (and
                                           ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(122,2-122,14)
                                           (or
                                            label_13
                                            ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(122,2-122,14)
                                            (Valid
                                             ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(122,2-122,14)
                                             (FStar.Algebra.Monoid.right_unitality_lemma
                                              U_zero
                                              Prims.prop
                                              @x0
                                              @x1)))
                                           ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(122,2-122,14)
                                           (or
                                            label_14
                                            ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(122,2-122,14)
                                            (Valid
                                             ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(122,2-122,14)
                                             (FStar.Algebra.Monoid.left_unitality_lemma
                                              U_zero
                                              Prims.prop
                                              @x0
                                              @x1)))
                                           ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(122,2-122,14)
                                           (or
                                            label_15
                                            ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(122,2-122,14)
                                            (Valid
                                             ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(122,2-122,14)
                                             (FStar.Algebra.Monoid.associativity_lemma
                                              U_zero
                                              Prims.prop
                                              @x1)))))
                                         :qid @query.28))))
                                     :qid @query.26)))
                                  :qid @query.25))))
                              :qid @query.23)))
                           :qid @query.22))))
                       :qid @query.20)))
                    :qid @query.19))))
                :qid @query.13))))
            :qid @query.7))))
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

; QUERY ID: (FStar.Algebra.Monoid.disjunction_monoid, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.bool () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
; _: bool -> _: bool -> bool
(declare-fun Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5 () Term)
; interpretation_Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,15-490,39); use=Prims.fst(490,15-490,39)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5)
     (and
      ;; def=Prims.fst(490,15-490,39); use=Prims.fst(490,15-490,39)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.bool) (HasType @x2 Prims.bool))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Prims_interpretation_Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(490,15-490,39); use=Prims.fst(490,15-490,39)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.bool) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Prims_interpretation_Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5))
    :qid Prims_interpretation_Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5))
  :named Prims_interpretation_Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; kinding_Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! (HasType Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5 (Tm_type U_zero))
  :named kinding_Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_AmpAmp @x0 @x1) Prims.bool))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid typing_Prims.op_AmpAmp))
  :named typing_Prims.op_AmpAmp))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_abs_8939a34eb92f993c93075a413a93c17c () Term)
; typing_Tm_abs_8939a34eb92f993c93075a413a93c17c
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_8939a34eb92f993c93075a413a93c17c Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5)
  :named typing_Tm_abs_8939a34eb92f993c93075a413a93c17c))
; interpretation_Tm_abs_8939a34eb92f993c93075a413a93c17c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(125,11-125,16); use=FStar.Algebra.Monoid.fst(125,19-125,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_8939a34eb92f993c93075a413a93c17c @x0) @x1)
     (Prims.op_AmpAmp @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_8939a34eb92f993c93075a413a93c17c @x0) @x1))
    :qid interpretation_Tm_abs_8939a34eb92f993c93075a413a93c17c))
  :named interpretation_Tm_abs_8939a34eb92f993c93075a413a93c17c))
; Encoding query formula : forall (b: (b1: Prims.bool -> b2: Prims.bool -> Prims.bool)).
;   (fun b1 b2 -> b1 && b2) == b ==>
;   FStar.Algebra.Monoid.right_unitality_lemma Prims.bool true b /\
;   FStar.Algebra.Monoid.left_unitality_lemma Prims.bool true b /\
;   FStar.Algebra.Monoid.associativity_lemma Prims.bool b
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bool_and_monoid’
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
   ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5)
       ;; def=FStar.Algebra.Monoid.fst(125,6-125,16); use=FStar.Algebra.Monoid.fst(125,6-125,27)
       (= Tm_abs_8939a34eb92f993c93075a413a93c17c @x0))
      ;; def=FStar.Algebra.Monoid.fst(51,14-51,109); use=FStar.Algebra.Monoid.fst(126,2-126,14)
      (and
       ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(126,2-126,14)
       (or
        label_1
        ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(126,2-126,14)
        (Valid
         ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(126,2-126,14)
         (FStar.Algebra.Monoid.right_unitality_lemma U_zero Prims.bool (BoxBool true) @x0)))
       ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(126,2-126,14)
       (or
        label_2
        ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(126,2-126,14)
        (Valid
         ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(126,2-126,14)
         (FStar.Algebra.Monoid.left_unitality_lemma U_zero Prims.bool (BoxBool true) @x0)))
       ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(126,2-126,14)
       (or
        label_3
        ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(126,2-126,14)
        (Valid
         ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(126,2-126,14)
         (FStar.Algebra.Monoid.associativity_lemma U_zero Prims.bool @x0)))))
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

; QUERY ID: (FStar.Algebra.Monoid.bool_and_monoid, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_BarBar (Term Term) Term)
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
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
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_abs_97a476600c466721ac503386d260fe4f () Term)
; typing_Tm_abs_97a476600c466721ac503386d260fe4f
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_97a476600c466721ac503386d260fe4f Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5)
  :named typing_Tm_abs_97a476600c466721ac503386d260fe4f))
; interpretation_Tm_abs_97a476600c466721ac503386d260fe4f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(129,10-129,15); use=FStar.Algebra.Monoid.fst(129,18-129,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_97a476600c466721ac503386d260fe4f @x0) @x1)
     (Prims.op_BarBar @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_97a476600c466721ac503386d260fe4f @x0) @x1))
    :qid interpretation_Tm_abs_97a476600c466721ac503386d260fe4f))
  :named interpretation_Tm_abs_97a476600c466721ac503386d260fe4f))
; Encoding query formula : forall (b: (b1: Prims.bool -> b2: Prims.bool -> Prims.bool)).
;   (fun b1 b2 -> b1 || b2) == b ==>
;   FStar.Algebra.Monoid.right_unitality_lemma Prims.bool false b /\
;   FStar.Algebra.Monoid.left_unitality_lemma Prims.bool false b /\
;   FStar.Algebra.Monoid.associativity_lemma Prims.bool b
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bool_or_monoid’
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
   ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5)
       ;; def=FStar.Algebra.Monoid.fst(129,6-129,15); use=FStar.Algebra.Monoid.fst(129,6-129,26)
       (= Tm_abs_97a476600c466721ac503386d260fe4f @x0))
      ;; def=FStar.Algebra.Monoid.fst(51,14-51,109); use=FStar.Algebra.Monoid.fst(130,2-130,14)
      (and
       ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(130,2-130,14)
       (or
        label_1
        ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(130,2-130,14)
        (Valid
         ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(130,2-130,14)
         (FStar.Algebra.Monoid.right_unitality_lemma U_zero Prims.bool (BoxBool false) @x0)))
       ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(130,2-130,14)
       (or
        label_2
        ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(130,2-130,14)
        (Valid
         ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(130,2-130,14)
         (FStar.Algebra.Monoid.left_unitality_lemma U_zero Prims.bool (BoxBool false) @x0)))
       ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(130,2-130,14)
       (or
        label_3
        ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(130,2-130,14)
        (Valid
         ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(130,2-130,14)
         (FStar.Algebra.Monoid.associativity_lemma U_zero Prims.bool @x0)))))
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

; QUERY ID: (FStar.Algebra.Monoid.bool_or_monoid, 1)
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_abs_5043f38a94b5783f1a2853ffc23a082c () Term)
; typing_Tm_abs_5043f38a94b5783f1a2853ffc23a082c
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_5043f38a94b5783f1a2853ffc23a082c Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5)
  :named typing_Tm_abs_5043f38a94b5783f1a2853ffc23a082c))
; interpretation_Tm_abs_5043f38a94b5783f1a2853ffc23a082c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(133,10-133,46); use=FStar.Algebra.Monoid.fst(133,19-133,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_5043f38a94b5783f1a2853ffc23a082c @x0) @x1)
     (Prims.op_AmpAmp (Prims.op_BarBar @x0 @x1) (Prims.op_Negation (Prims.op_AmpAmp @x0 @x1))))
    :pattern ((ApplyTT (ApplyTT Tm_abs_5043f38a94b5783f1a2853ffc23a082c @x0) @x1))
    :qid interpretation_Tm_abs_5043f38a94b5783f1a2853ffc23a082c))
  :named interpretation_Tm_abs_5043f38a94b5783f1a2853ffc23a082c))
; Encoding query formula : forall (b: (b1: Prims.bool -> b2: Prims.bool -> Prims.bool)).
;   (fun b1 b2 -> (b1 || b2) && Prims.op_Negation (b1 && b2)) == b ==>
;   FStar.Algebra.Monoid.right_unitality_lemma Prims.bool false b /\
;   FStar.Algebra.Monoid.left_unitality_lemma Prims.bool false b /\
;   FStar.Algebra.Monoid.associativity_lemma Prims.bool b
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bool_xor_monoid’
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
   ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Tm_arrow_a41b9b98d4288401e09e5c3b51ccc4f5)
       ;; def=FStar.Algebra.Monoid.fst(133,6-133,46); use=FStar.Algebra.Monoid.fst(133,6-133,46)
       (= Tm_abs_5043f38a94b5783f1a2853ffc23a082c @x0))
      ;; def=FStar.Algebra.Monoid.fst(51,14-51,109); use=FStar.Algebra.Monoid.fst(134,2-134,14)
      (and
       ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(134,2-134,14)
       (or
        label_1
        ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(134,2-134,14)
        (Valid
         ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(134,2-134,14)
         (FStar.Algebra.Monoid.right_unitality_lemma U_zero Prims.bool (BoxBool false) @x0)))
       ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(134,2-134,14)
       (or
        label_2
        ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(134,2-134,14)
        (Valid
         ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(134,2-134,14)
         (FStar.Algebra.Monoid.left_unitality_lemma U_zero Prims.bool (BoxBool false) @x0)))
       ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(134,2-134,14)
       (or
        label_3
        ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(134,2-134,14)
        (Valid
         ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(134,2-134,14)
         (FStar.Algebra.Monoid.associativity_lemma U_zero Prims.bool @x0)))))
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

; QUERY ID: (FStar.Algebra.Monoid.bool_xor_monoid, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok (Universe) Term)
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
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
; projectee: monoid m -> _: m -> _: m -> m
(declare-fun Tm_arrow_629a218f62a315d32bc29220d13cb23a (Universe) Term)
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
; kinding_Tm_arrow_629a218f62a315d32bc29220d13cb23a
;;; Fact-ids: Name FStar.Algebra.Monoid.__proj__Monoid__item__mult; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(39,13-40,10); use=FStar.Algebra.Monoid.fst(39,13-40,10)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_629a218f62a315d32bc29220d13cb23a @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_629a218f62a315d32bc29220d13cb23a @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_629a218f62a315d32bc29220d13cb23a))
  :named kinding_Tm_arrow_629a218f62a315d32bc29220d13cb23a))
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
(declare-fun uu___235 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; x: option a -> y: option a -> option a
(declare-fun Tm_arrow_e236aecf7f1662aba597fd1ead28e470 (Universe Term) Term)
; kinding_Tm_arrow_e236aecf7f1662aba597fd1ead28e470
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(137,16-137,24); use=FStar.Algebra.Monoid.fst(137,16-140,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_e236aecf7f1662aba597fd1ead28e470 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_e236aecf7f1662aba597fd1ead28e470 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e236aecf7f1662aba597fd1ead28e470))
  :named kinding_Tm_arrow_e236aecf7f1662aba597fd1ead28e470))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(137,16-137,24); use=FStar.Algebra.Monoid.fst(137,16-140,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e236aecf7f1662aba597fd1ead28e470 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e236aecf7f1662aba597fd1ead28e470 @u2 @x3)))
    :qid FStar.Algebra.Monoid_pre_typing_Tm_arrow_e236aecf7f1662aba597fd1ead28e470))
  :named FStar.Algebra.Monoid_pre_typing_Tm_arrow_e236aecf7f1662aba597fd1ead28e470))
; interpretation_Tm_arrow_e236aecf7f1662aba597fd1ead28e470
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(137,16-137,24); use=FStar.Algebra.Monoid.fst(137,16-140,18)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e236aecf7f1662aba597fd1ead28e470 @u1 @x2))
     (and
      ;; def=FStar.Algebra.Monoid.fst(137,16-137,24); use=FStar.Algebra.Monoid.fst(137,16-140,18)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.Pervasives.Native.option @u1 @x2))
          (HasType @x4 (FStar.Pervasives.Native.option @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) (FStar.Pervasives.Native.option @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_e236aecf7f1662aba597fd1ead28e470.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.Monoid.fst(137,16-137,24); use=FStar.Algebra.Monoid.fst(137,16-140,18)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Pervasives.Native.option @u1 @x2))
         (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_e236aecf7f1662aba597fd1ead28e470.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e236aecf7f1662aba597fd1ead28e470 @u1 @x2)))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_e236aecf7f1662aba597fd1ead28e470))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_e236aecf7f1662aba597fd1ead28e470))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_df0310f56f6a6948f636caa8aed33320))
  :named @kick_partial_app_df0310f56f6a6948f636caa8aed33320))

(declare-fun Tm_abs_be98751468ae7066aac768486da870ba (Universe Term Term) Term)
; typing_Tm_abs_be98751468ae7066aac768486da870ba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(138,4-140,18); use=FStar.Algebra.Monoid.fst(138,4-140,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_be98751468ae7066aac768486da870ba @u0 @x1 @x2)
     (Tm_arrow_e236aecf7f1662aba597fd1ead28e470 @u0 @x1))
    :pattern ((Tm_abs_be98751468ae7066aac768486da870ba @u0 @x1 @x2))
    :qid typing_Tm_abs_be98751468ae7066aac768486da870ba))
  :named typing_Tm_abs_be98751468ae7066aac768486da870ba))
; interpretation_Tm_abs_be98751468ae7066aac768486da870ba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(138,4-140,18); use=FStar.Algebra.Monoid.fst(138,4-140,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_be98751468ae7066aac768486da870ba @u2 @x3 @x4) @x0) @x1)
     (let
       ((@lb5
         (FStar.Pervasives.Native.Mktuple2
          @u2
          @u2
          (FStar.Pervasives.Native.option @u2 @x3)
          (FStar.Pervasives.Native.option @u2 @x3)
          @x0
          @x1)))
      (ite
       (and
        (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
        (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
       (FStar.Pervasives.Native.Some
        @u2
        @x3
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u2) @x3) @x4)
          (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
       (FStar.Pervasives.Native.None @u2 @x3))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_be98751468ae7066aac768486da870ba @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_be98751468ae7066aac768486da870ba))
  :named interpretation_Tm_abs_be98751468ae7066aac768486da870ba))
; Encoding query formula : forall (a: Type) (m: FStar.Algebra.Monoid.monoid a).
;   (* - Could not prove post-condition *)
;   forall (b:
;     (x: FStar.Pervasives.Native.option a -> y: FStar.Pervasives.Native.option a
;         -> FStar.Pervasives.Native.option a)).
;     (fun x y ->
;         (match x, y with
;           | FStar.Pervasives.Native.Some x0, FStar.Pervasives.Native.Some y0 ->
;             FStar.Pervasives.Native.Some (m.mult x0 y0)
;           | _, _ -> FStar.Pervasives.Native.None)
;         <:
;         FStar.Pervasives.Native.option a) ==
;     b ==>
;     FStar.Algebra.Monoid.right_unitality_lemma (FStar.Pervasives.Native.option a)
;       (FStar.Pervasives.Native.Some m.unit)
;       b /\
;     FStar.Algebra.Monoid.left_unitality_lemma (FStar.Pervasives.Native.option a)
;       (FStar.Pervasives.Native.Some m.unit)
;       b /\ FStar.Algebra.Monoid.associativity_lemma (FStar.Pervasives.Native.option a) b
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lift_monoid_option’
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
      (and (HasType @x0 (Tm_type uu___235)) (HasType @x1 (FStar.Algebra.Monoid.monoid uu___235 @x0)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Algebra.Monoid.fst(136,67-142,44)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_e236aecf7f1662aba597fd1ead28e470 uu___235 @x0))
          ;; def=FStar.Algebra.Monoid.fst(137,6-140,18); use=FStar.Algebra.Monoid.fst(137,6-140,18)
          (= (Tm_abs_be98751468ae7066aac768486da870ba uu___235 @x0 @x1) @x2))
         ;; def=FStar.Algebra.Monoid.fst(51,14-51,109); use=FStar.Algebra.Monoid.fst(142,2-142,14)
         (and
          ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(142,2-142,14)
          (or
           label_1
           ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(142,2-142,14)
           (Valid
            ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(142,2-142,14)
            (FStar.Algebra.Monoid.right_unitality_lemma
             uu___235
             (FStar.Pervasives.Native.option uu___235 @x0)
             (FStar.Pervasives.Native.Some
              uu___235
              @x0
              (FStar.Algebra.Monoid.__proj__Monoid__item__unit uu___235 @x0 @x1))
             @x2)))
          ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(142,2-142,14)
          (or
           label_2
           ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(142,2-142,14)
           (Valid
            ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(142,2-142,14)
            (FStar.Algebra.Monoid.left_unitality_lemma
             uu___235
             (FStar.Pervasives.Native.option uu___235 @x0)
             (FStar.Pervasives.Native.Some
              uu___235
              @x0
              (FStar.Algebra.Monoid.__proj__Monoid__item__unit uu___235 @x0 @x1))
             @x2)))
          ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(142,2-142,14)
          (or
           label_3
           ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(142,2-142,14)
           (Valid
            ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(142,2-142,14)
            (FStar.Algebra.Monoid.associativity_lemma
             uu___235
             (FStar.Pervasives.Native.option uu___235 @x0)
             @x2)))))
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

; QUERY ID: (FStar.Algebra.Monoid.lift_monoid_option, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(push) ;; push{2
; Constructor
(declare-fun
 FStar.Algebra.Monoid.MonoidMorphism
 (Universe Universe Term Term Term Term Term Term Term)
 Term)
; Constructor base
(declare-fun FStar.Algebra.Monoid.MonoidMorphism@base (Universe Universe Term Term) Term)
; Projector
(declare-fun FStar.Algebra.Monoid.MonoidMorphism_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.Monoid.MonoidMorphism_@1 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.Monoid.MonoidMorphism_@mult (Term) Term)
; Projector
(declare-fun FStar.Algebra.Monoid.MonoidMorphism_@unit (Term) Term)
; Constructor
(declare-fun FStar.Algebra.Monoid.monoid_morphism (Universe Universe Term Term Term Term Term) Term)
; token
(declare-fun FStar.Algebra.Monoid.monoid_morphism@tok (Universe Universe) Term)
(declare-fun
 FStar.Algebra.Monoid.monoid_morphism_mult_lemma
 (Universe Universe Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Algebra.Monoid.monoid_morphism_unit_lemma
 (Universe Universe Term Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_abc14dcc7ce702f28e40a1deef276441
 (Term Universe Universe Term Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_e186ce5183bf6857c57b34e76643f714
 (Term Universe Universe Term Term Term Term)
 Term)
; _: a -> b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; Discriminator definition
(define-fun is-FStar.Algebra.Monoid.MonoidMorphism ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 295)
  (exists ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     __@x0
     (FStar.Algebra.Monoid.MonoidMorphism
      (FStar.Algebra.Monoid.MonoidMorphism_@0 __@x0)
      (FStar.Algebra.Monoid.MonoidMorphism_@1 __@x0)
      @x0
      @x1
      @x2
      @x3
      @x4
      (FStar.Algebra.Monoid.MonoidMorphism_@unit __@x0)
      (FStar.Algebra.Monoid.MonoidMorphism_@mult __@x0)))
    :qid is-FStar.Algebra.Monoid.MonoidMorphism))))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.Monoid.lift_monoid_option; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_2b7b68b5efec827cc7fe5f7d9743b16b))
  :named @kick_partial_app_2b7b68b5efec827cc7fe5f7d9743b16b))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_8f26c1d289da7f75ee054c8b4f8e53a4))
  :named @kick_partial_app_8f26c1d289da7f75ee054c8b4f8e53a4))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_a984eef9e6fc5da2c353eb1f7adca096))
  :named @kick_partial_app_a984eef9e6fc5da2c353eb1f7adca096))
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_unit_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(146,33-146,37); use=FStar.Algebra.Monoid.fst(146,47-146,53)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.Algebra.Monoid.fst(146,33-146,37); use=FStar.Algebra.Monoid.fst(146,47-146,53)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; Constructor base
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (is-FStar.Algebra.Monoid.MonoidMorphism
      (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     (=
      (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.Algebra.Monoid.MonoidMorphism@base @u0 @u1 @x7 @x8)))
    :pattern ((FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_base_FStar.Algebra.Monoid.MonoidMorphism))
  :named constructor_base_FStar.Algebra.Monoid.MonoidMorphism))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     295
     (Term_constr_id (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Algebra.Monoid.MonoidMorphism))
  :named constructor_distinct_FStar.Algebra.Monoid.MonoidMorphism))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= 286 (Term_constr_id (FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid constructor_distinct_FStar.Algebra.Monoid.monoid_morphism))
  :named constructor_distinct_FStar.Algebra.Monoid.monoid_morphism))
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.Monoid.monoid_morphism @u1 @u2 @x10 @x11 @x12 @x13 @x14))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (Tm_type @u2))
      (HasTypeFuel @u0 @x12 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x10 @x11 @u1 @u2))
      (HasTypeFuel @u0 @x13 (FStar.Algebra.Monoid.monoid @u1 @x10))
      (HasTypeFuel @u0 @x14 (FStar.Algebra.Monoid.monoid @u2 @x11))
      (HasTypeFuel
       @u0
       @x8
       (Prims.squash
        (FStar.Algebra.Monoid.monoid_morphism_unit_lemma @u1 @u2 @x10 @x11 @x12 @x13 @x14)))
      (HasTypeFuel
       @u0
       @x9
       (Prims.squash
        (FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u1 @u2 @x10 @x11 @x12 @x13 @x14)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.Monoid.monoid_morphism @u1 @u2 @x10 @x11 @x12 @x13 @x14)))
    :qid data_elim_FStar.Algebra.Monoid.MonoidMorphism))
  :named data_elim_FStar.Algebra.Monoid.MonoidMorphism))
; data constructor typing intro
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x3 @x4 @u1 @u2))
      (HasTypeFuel @u0 @x6 (FStar.Algebra.Monoid.monoid @u1 @x3))
      (HasTypeFuel @u0 @x7 (FStar.Algebra.Monoid.monoid @u2 @x4))
      (HasTypeFuel
       @u0
       @x8
       (Prims.squash (FStar.Algebra.Monoid.monoid_morphism_unit_lemma @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
      (HasTypeFuel
       @u0
       @x9
       (Prims.squash (FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u1 @u2 @x3 @x4 @x5 @x6 @x7))))
     (HasTypeFuel
      @u0
      (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.Monoid.monoid_morphism @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.Monoid.monoid_morphism @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid data_typing_intro_FStar.Algebra.Monoid.MonoidMorphism@tok))
  :named data_typing_intro_FStar.Algebra.Monoid.MonoidMorphism@tok))
; Equation for FStar.Algebra.Monoid.monoid_morphism_mult_lemma
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(149,4-149,30); use=FStar.Algebra.Monoid.fst(149,4-149,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Prims.l_Forall @u0 @x2 (Tm_abs_e186ce5183bf6857c57b34e76643f714 @x2 @u0 @u1 @x3 @x6 @x4 @x5)))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid defn_equation_FStar.Algebra.Monoid.monoid_morphism_mult_lemma))
  :named defn_equation_FStar.Algebra.Monoid.monoid_morphism_mult_lemma))
; Equation for FStar.Algebra.Monoid.monoid_morphism_mult_lemma
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(149,4-149,30); use=FStar.Algebra.Monoid.fst(149,4-149,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Valid (FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6))
     ;; def=FStar.Algebra.Monoid.fst(150,2-150,72); use=FStar.Algebra.Monoid.fst(150,2-150,72)
     (forall ((@x7 Term) (@x8 Term))
      (! (implies
        (and (HasType @x7 @x2) (HasType @x8 @x2))
        ;; def=FStar.Algebra.Monoid.fst(150,18-150,72); use=FStar.Algebra.Monoid.fst(150,18-150,72)
        (=
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u1) @x3) @x6)
           (ApplyTT @x4 @x7))
          (ApplyTT @x4 @x8))
         (ApplyTT
          @x4
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x2) @x5)
            @x7)
           @x8))))
       :qid equation_FStar.Algebra.Monoid.monoid_morphism_mult_lemma.1)))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_FStar.Algebra.Monoid.monoid_morphism_mult_lemma))
  :named equation_FStar.Algebra.Monoid.monoid_morphism_mult_lemma))
; Equation for FStar.Algebra.Monoid.monoid_morphism_unit_lemma
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_unit_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(146,4-146,30); use=FStar.Algebra.Monoid.fst(146,4-146,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.Monoid.monoid_morphism_unit_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Prims.eq2
      @u1
      @x3
      (ApplyTT @x4 (FStar.Algebra.Monoid.__proj__Monoid__item__unit @u0 @x2 @x5))
      (FStar.Algebra.Monoid.__proj__Monoid__item__unit @u1 @x3 @x6)))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism_unit_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_FStar.Algebra.Monoid.monoid_morphism_unit_lemma))
  :named equation_FStar.Algebra.Monoid.monoid_morphism_unit_lemma))
; fresh token
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 287 (Term_constr_id (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1)))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1))
    :qid fresh_token_FStar.Algebra.Monoid.monoid_morphism@tok))
  :named fresh_token_FStar.Algebra.Monoid.monoid_morphism@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.Monoid.monoid_morphism @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (is-FStar.Algebra.Monoid.MonoidMorphism @x1)
      (= @u2 (FStar.Algebra.Monoid.MonoidMorphism_@0 @x1))
      (= @u3 (FStar.Algebra.Monoid.MonoidMorphism_@1 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (FStar.Algebra.Monoid.monoid_morphism @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid fuel_guarded_inversion_FStar.Algebra.Monoid.monoid_morphism))
  :named fuel_guarded_inversion_FStar.Algebra.Monoid.monoid_morphism))
; interpretation_Tm_abs_abc14dcc7ce702f28e40a1deef276441
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(150,9-150,72); use=FStar.Algebra.Monoid.fst(150,9-150,72)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT (Tm_abs_abc14dcc7ce702f28e40a1deef276441 @x1 @u2 @u3 @x4 @x5 @x6 @x7 @x8) @x0)
     (Prims.eq2
      @u3
      @x4
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u3) @x4) @x5)
        (ApplyTT @x6 @x7))
       (ApplyTT @x6 @x0))
      (ApplyTT
       @x6
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u2) @x1) @x8)
         @x7)
        @x0))))
    :pattern
     ((ApplyTT (Tm_abs_abc14dcc7ce702f28e40a1deef276441 @x1 @u2 @u3 @x4 @x5 @x6 @x7 @x8) @x0))
    :qid interpretation_Tm_abs_abc14dcc7ce702f28e40a1deef276441))
  :named interpretation_Tm_abs_abc14dcc7ce702f28e40a1deef276441))
; interpretation_Tm_abs_e186ce5183bf6857c57b34e76643f714
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(150,9-150,72); use=FStar.Algebra.Monoid.fst(150,9-150,72)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_e186ce5183bf6857c57b34e76643f714 @x1 @u2 @u3 @x4 @x5 @x6 @x7) @x0)
     (Prims.l_Forall
      @u2
      @x1
      (Tm_abs_abc14dcc7ce702f28e40a1deef276441 @x1 @u2 @u3 @x4 @x5 @x6 @x0 @x7)))
    :pattern ((ApplyTT (Tm_abs_e186ce5183bf6857c57b34e76643f714 @x1 @u2 @u3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_e186ce5183bf6857c57b34e76643f714))
  :named interpretation_Tm_abs_e186ce5183bf6857c57b34e76643f714))
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! (and
   ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1))
     :pattern ((FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1))
     :qid kinding_FStar.Algebra.Monoid.monoid_morphism@tok))
   ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2))
     :qid kinding_FStar.Algebra.Monoid.monoid_morphism@tok.1))
   ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3))
     :pattern ((ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3))
     :qid kinding_FStar.Algebra.Monoid.monoid_morphism@tok.2))
   ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (IsTotFun
      (ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3) @x4))
     :pattern
      ((ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3) @x4))
     :qid kinding_FStar.Algebra.Monoid.monoid_morphism@tok.3))
   ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3) @x4)
       @x5))
     :pattern
      ((ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3) @x4)
        @x5))
     :qid kinding_FStar.Algebra.Monoid.monoid_morphism@tok.4))
   ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x2 (Tm_type @u0))
       (HasType @x3 (Tm_type @u1))
       (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))
       (HasType @x5 (FStar.Algebra.Monoid.monoid @u0 @x2))
       (HasType @x6 (FStar.Algebra.Monoid.monoid @u1 @x3)))
      (HasType (FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6) (Tm_type U_zero)))
     :pattern ((FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6))
     :qid kinding_FStar.Algebra.Monoid.monoid_morphism@tok.5)))
  :named kinding_FStar.Algebra.Monoid.monoid_morphism@tok))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(150,2-150,72); use=FStar.Algebra.Monoid.fst(150,2-150,72)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.l_Forall @u0 @x1 (Tm_abs_e186ce5183bf6857c57b34e76643f714 @x1 @u0 @u2 @x3 @x4 @x5 @x6)))
     ;; def=FStar.Algebra.Monoid.fst(150,2-150,72); use=FStar.Algebra.Monoid.fst(150,2-150,72)
     (forall ((@x7 Term) (@x8 Term))
      (! (implies
        (and (HasType @x7 @x1) (HasType @x8 @x1))
        ;; def=FStar.Algebra.Monoid.fst(150,18-150,72); use=FStar.Algebra.Monoid.fst(150,18-150,72)
        (=
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u2) @x3) @x4)
           (ApplyTT @x5 @x7))
          (ApplyTT @x5 @x8))
         (ApplyTT
          @x5
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x6)
            @x7)
           @x8))))
       :qid l_quant_interp_9a72207f7eda5be8d567ba25f4672bfb.1)))
    :pattern
     ((Valid
       (Prims.l_Forall @u0 @x1 (Tm_abs_e186ce5183bf6857c57b34e76643f714 @x1 @u0 @u2 @x3 @x4 @x5 @x6))))
    :qid l_quant_interp_9a72207f7eda5be8d567ba25f4672bfb))
  :named l_quant_interp_9a72207f7eda5be8d567ba25f4672bfb))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.Monoid.MonoidMorphism_@0
      (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@0))
  :named projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.Monoid.MonoidMorphism_@1
      (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u1)
    :pattern ((FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@1))
  :named projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.Monoid.MonoidMorphism_@mult
      (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@mult))
  :named projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@mult))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.Monoid.MonoidMorphism_@unit
      (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@unit))
  :named projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@unit))
; subterm ordering
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.Monoid.monoid_morphism @u1 @u2 @x10 @x11 @x12 @x13 @x14))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.Monoid.monoid_morphism @u1 @u2 @x10 @x11 @x12 @x13 @x14)))
    :qid subterm_ordering_FStar.Algebra.Monoid.MonoidMorphism))
  :named subterm_ordering_FStar.Algebra.Monoid.MonoidMorphism))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3) @x4)
       @x5)
      @x6)
     (FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       @x6))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid token_correspondence_FStar.Algebra.Monoid.monoid_morphism@tok))
  :named token_correspondence_FStar.Algebra.Monoid.monoid_morphism@tok))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(149,4-149,30); use=FStar.Algebra.Monoid.fst(149,4-149,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))
      (HasType @x5 (FStar.Algebra.Monoid.monoid @u0 @x2))
      (HasType @x6 (FStar.Algebra.Monoid.monoid @u1 @x3)))
     (HasType
      (FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6)
      Prims.prop))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Algebra.Monoid.monoid_morphism_mult_lemma))
  :named typing_FStar.Algebra.Monoid.monoid_morphism_mult_lemma))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_unit_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(146,4-146,30); use=FStar.Algebra.Monoid.fst(146,4-146,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))
      (HasType @x5 (FStar.Algebra.Monoid.monoid @u0 @x2))
      (HasType @x6 (FStar.Algebra.Monoid.monoid @u1 @x3)))
     (HasType
      (FStar.Algebra.Monoid.monoid_morphism_unit_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6)
      Prims.prop))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism_unit_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Algebra.Monoid.monoid_morphism_unit_lemma))
  :named typing_FStar.Algebra.Monoid.monoid_morphism_unit_lemma))
; typing_Tm_abs_abc14dcc7ce702f28e40a1deef276441
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(150,9-150,72); use=FStar.Algebra.Monoid.fst(150,9-150,72)
  (forall
    ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_abs_abc14dcc7ce702f28e40a1deef276441 @x0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_abc14dcc7ce702f28e40a1deef276441 @x0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_Tm_abs_abc14dcc7ce702f28e40a1deef276441))
  :named typing_Tm_abs_abc14dcc7ce702f28e40a1deef276441))
; typing_Tm_abs_e186ce5183bf6857c57b34e76643f714
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(150,9-150,72); use=FStar.Algebra.Monoid.fst(150,9-150,72)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_e186ce5183bf6857c57b34e76643f714 @x0 @u1 @u2 @x3 @x4 @x5 @x6)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_e186ce5183bf6857c57b34e76643f714 @x0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_e186ce5183bf6857c57b34e76643f714))
  :named typing_Tm_abs_e186ce5183bf6857c57b34e76643f714))
(push) ;; push{3
; universe local constant
(declare-fun uu___91 () Universe)
; universe local constant
(declare-fun uu___92 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (f: (_: a -> b))
;   (ma: FStar.Algebra.Monoid.monoid a)
;   (mb: FStar.Algebra.Monoid.monoid b).
;   Prims.hasEq a /\ Prims.hasEq b /\
;   (forall (a: Type)
;       (b: Type)
;       (f: (_: a -> b))
;       (ma: FStar.Algebra.Monoid.monoid a)
;       (mb: FStar.Algebra.Monoid.monoid b).
;       {:pattern Prims.hasEq (FStar.Algebra.Monoid.monoid_morphism f ma mb)}
;       Prims.hasEq a /\ Prims.hasEq b ==> Prims.hasEq (FStar.Algebra.Monoid.monoid_morphism f ma mb)) ==>
;   (forall (unit: Prims.squash (FStar.Algebra.Monoid.monoid_morphism_unit_lemma f ma mb))
;       (mult: Prims.squash (FStar.Algebra.Monoid.monoid_morphism_mult_lemma f ma mb)).
;       Prims.hasEq (Prims.squash (FStar.Algebra.Monoid.monoid_morphism_unit_lemma f ma mb)) /\
;       Prims.hasEq (Prims.squash (FStar.Algebra.Monoid.monoid_morphism_mult_lemma f ma mb)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘type FStar.Algebra.Monoid.monoid_morphism’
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
       (HasType @x0 (Tm_type uu___91))
       (HasType @x1 (Tm_type uu___92))
       (HasType @x2 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 uu___91 uu___92))
       (HasType @x3 (FStar.Algebra.Monoid.monoid uu___91 @x0))
       (HasType @x4 (FStar.Algebra.Monoid.monoid uu___92 @x1))
       ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
       (Valid
        ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
        (Prims.hasEq uu___91 @x0))
       ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
       (Valid
        ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
        (Prims.hasEq uu___92 @x1))
       ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
       (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
        (! (implies
          (and
           (HasType @x5 (Tm_type uu___91))
           (HasType @x6 (Tm_type uu___92))
           (HasType @x7 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x5 @x6 uu___91 uu___92))
           (HasType @x8 (FStar.Algebra.Monoid.monoid uu___91 @x5))
           (HasType @x9 (FStar.Algebra.Monoid.monoid uu___92 @x6))
           ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
           (Valid
            ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
            (Prims.hasEq uu___91 @x5))
           ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
           (Valid
            ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
            (Prims.hasEq uu___92 @x6)))
          ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
          (Valid
           ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
           (Prims.hasEq
            U_zero
            (FStar.Algebra.Monoid.monoid_morphism uu___91 uu___92 @x5 @x6 @x7 @x8 @x9))))
         :pattern
          ((Prims.hasEq
            U_zero
            (FStar.Algebra.Monoid.monoid_morphism uu___91 uu___92 @x5 @x6 @x7 @x8 @x9)))
         :qid @query.1)))
      ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType
           @x5
           (Prims.squash
            (FStar.Algebra.Monoid.monoid_morphism_unit_lemma uu___91 uu___92 @x0 @x1 @x2 @x3 @x4)))
          (HasType
           @x6
           (Prims.squash
            (FStar.Algebra.Monoid.monoid_morphism_mult_lemma uu___91 uu___92 @x0 @x1 @x2 @x3 @x4))))
         ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
         (and
          ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(154,9-154,52)
          (or
           label_1
           ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
           (Valid
            ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
            (Prims.hasEq
             U_zero
             (Prims.squash
              (FStar.Algebra.Monoid.monoid_morphism_unit_lemma uu___91 uu___92 @x0 @x1 @x2 @x3 @x4)))))
          ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(155,9-155,52)
          (or
           label_2
           ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
           (Valid
            ;; def=FStar.Algebra.Monoid.fst(152,0-156,27); use=FStar.Algebra.Monoid.fst(152,0-156,27)
            (Prims.hasEq
             U_zero
             (Prims.squash
              (FStar.Algebra.Monoid.monoid_morphism_mult_lemma uu___91 uu___92 @x0 @x1 @x2 @x3 @x4)))))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.Monoid.monoid_morphism, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
; Constructor
(declare-fun
 FStar.Algebra.Monoid.MonoidMorphism
 (Universe Universe Term Term Term Term Term Term Term)
 Term)
; Constructor base
(declare-fun FStar.Algebra.Monoid.MonoidMorphism@base (Universe Universe Term Term) Term)
; Projector
(declare-fun FStar.Algebra.Monoid.MonoidMorphism_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.Monoid.MonoidMorphism_@1 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.Monoid.MonoidMorphism_@mult (Term) Term)
; Projector
(declare-fun FStar.Algebra.Monoid.MonoidMorphism_@unit (Term) Term)
; Constructor
(declare-fun FStar.Algebra.Monoid.monoid_morphism (Universe Universe Term Term Term Term Term) Term)
; token
(declare-fun FStar.Algebra.Monoid.monoid_morphism@tok (Universe Universe) Term)
(declare-fun
 FStar.Algebra.Monoid.monoid_morphism_mult_lemma
 (Universe Universe Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Algebra.Monoid.monoid_morphism_unit_lemma
 (Universe Universe Term Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_abc14dcc7ce702f28e40a1deef276441
 (Term Universe Universe Term Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_e186ce5183bf6857c57b34e76643f714
 (Term Universe Universe Term Term Term Term)
 Term)
; _: a -> b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; Discriminator definition
(define-fun is-FStar.Algebra.Monoid.MonoidMorphism ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 316)
  (exists ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     __@x0
     (FStar.Algebra.Monoid.MonoidMorphism
      (FStar.Algebra.Monoid.MonoidMorphism_@0 __@x0)
      (FStar.Algebra.Monoid.MonoidMorphism_@1 __@x0)
      @x0
      @x1
      @x2
      @x3
      @x4
      (FStar.Algebra.Monoid.MonoidMorphism_@unit __@x0)
      (FStar.Algebra.Monoid.MonoidMorphism_@mult __@x0)))
    :qid is-FStar.Algebra.Monoid.MonoidMorphism))))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.Monoid.lift_monoid_option; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_2b7b68b5efec827cc7fe5f7d9743b16b))
  :named @kick_partial_app_2b7b68b5efec827cc7fe5f7d9743b16b))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_8f26c1d289da7f75ee054c8b4f8e53a4))
  :named @kick_partial_app_8f26c1d289da7f75ee054c8b4f8e53a4))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.Monoid.__proj__Monoid__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_a984eef9e6fc5da2c353eb1f7adca096))
  :named @kick_partial_app_a984eef9e6fc5da2c353eb1f7adca096))
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_unit_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(146,33-146,37); use=FStar.Algebra.Monoid.fst(146,47-146,53)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.Algebra.Monoid.fst(146,33-146,37); use=FStar.Algebra.Monoid.fst(146,47-146,53)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; Assumption: FStar.Algebra.Monoid.monoid_morphism__uu___haseq
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism__uu___haseq; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_type @u1))
        (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))
        (HasType @x5 (FStar.Algebra.Monoid.monoid @u0 @x2))
        (HasType @x6 (FStar.Algebra.Monoid.monoid @u1 @x3))
        (Valid (Prims.hasEq @u0 @x2))
        (Valid (Prims.hasEq @u1 @x3)))
       (Valid
        (Prims.hasEq U_zero (FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
      :pattern
       ((Prims.hasEq U_zero (FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
      :qid assumption_FStar.Algebra.Monoid.monoid_morphism__uu___haseq.1))
    :qid assumption_FStar.Algebra.Monoid.monoid_morphism__uu___haseq))
  :named assumption_FStar.Algebra.Monoid.monoid_morphism__uu___haseq))
; Constructor base
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (is-FStar.Algebra.Monoid.MonoidMorphism
      (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     (=
      (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.Algebra.Monoid.MonoidMorphism@base @u0 @u1 @x7 @x8)))
    :pattern ((FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_base_FStar.Algebra.Monoid.MonoidMorphism))
  :named constructor_base_FStar.Algebra.Monoid.MonoidMorphism))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     316
     (Term_constr_id (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Algebra.Monoid.MonoidMorphism))
  :named constructor_distinct_FStar.Algebra.Monoid.MonoidMorphism))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= 307 (Term_constr_id (FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid constructor_distinct_FStar.Algebra.Monoid.monoid_morphism))
  :named constructor_distinct_FStar.Algebra.Monoid.monoid_morphism))
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.Monoid.monoid_morphism @u1 @u2 @x10 @x11 @x12 @x13 @x14))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (Tm_type @u2))
      (HasTypeFuel @u0 @x12 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x10 @x11 @u1 @u2))
      (HasTypeFuel @u0 @x13 (FStar.Algebra.Monoid.monoid @u1 @x10))
      (HasTypeFuel @u0 @x14 (FStar.Algebra.Monoid.monoid @u2 @x11))
      (HasTypeFuel
       @u0
       @x8
       (Prims.squash
        (FStar.Algebra.Monoid.monoid_morphism_unit_lemma @u1 @u2 @x10 @x11 @x12 @x13 @x14)))
      (HasTypeFuel
       @u0
       @x9
       (Prims.squash
        (FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u1 @u2 @x10 @x11 @x12 @x13 @x14)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.Monoid.monoid_morphism @u1 @u2 @x10 @x11 @x12 @x13 @x14)))
    :qid data_elim_FStar.Algebra.Monoid.MonoidMorphism))
  :named data_elim_FStar.Algebra.Monoid.MonoidMorphism))
; data constructor typing intro
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x3 @x4 @u1 @u2))
      (HasTypeFuel @u0 @x6 (FStar.Algebra.Monoid.monoid @u1 @x3))
      (HasTypeFuel @u0 @x7 (FStar.Algebra.Monoid.monoid @u2 @x4))
      (HasTypeFuel
       @u0
       @x8
       (Prims.squash (FStar.Algebra.Monoid.monoid_morphism_unit_lemma @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
      (HasTypeFuel
       @u0
       @x9
       (Prims.squash (FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u1 @u2 @x3 @x4 @x5 @x6 @x7))))
     (HasTypeFuel
      @u0
      (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.Monoid.monoid_morphism @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.Monoid.monoid_morphism @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid data_typing_intro_FStar.Algebra.Monoid.MonoidMorphism@tok))
  :named data_typing_intro_FStar.Algebra.Monoid.MonoidMorphism@tok))
; Equation for FStar.Algebra.Monoid.monoid_morphism_mult_lemma
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(149,4-149,30); use=FStar.Algebra.Monoid.fst(149,4-149,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Prims.l_Forall @u0 @x2 (Tm_abs_e186ce5183bf6857c57b34e76643f714 @x2 @u0 @u1 @x3 @x6 @x4 @x5)))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid defn_equation_FStar.Algebra.Monoid.monoid_morphism_mult_lemma))
  :named defn_equation_FStar.Algebra.Monoid.monoid_morphism_mult_lemma))
; Equation for FStar.Algebra.Monoid.monoid_morphism_mult_lemma
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(149,4-149,30); use=FStar.Algebra.Monoid.fst(149,4-149,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Valid (FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6))
     ;; def=FStar.Algebra.Monoid.fst(150,2-150,72); use=FStar.Algebra.Monoid.fst(150,2-150,72)
     (forall ((@x7 Term) (@x8 Term))
      (! (implies
        (and (HasType @x7 @x2) (HasType @x8 @x2))
        ;; def=FStar.Algebra.Monoid.fst(150,18-150,72); use=FStar.Algebra.Monoid.fst(150,18-150,72)
        (=
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u1) @x3) @x6)
           (ApplyTT @x4 @x7))
          (ApplyTT @x4 @x8))
         (ApplyTT
          @x4
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x2) @x5)
            @x7)
           @x8))))
       :qid equation_FStar.Algebra.Monoid.monoid_morphism_mult_lemma.1)))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_FStar.Algebra.Monoid.monoid_morphism_mult_lemma))
  :named equation_FStar.Algebra.Monoid.monoid_morphism_mult_lemma))
; Equation for FStar.Algebra.Monoid.monoid_morphism_unit_lemma
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_unit_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(146,4-146,30); use=FStar.Algebra.Monoid.fst(146,4-146,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.Monoid.monoid_morphism_unit_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Prims.eq2
      @u1
      @x3
      (ApplyTT @x4 (FStar.Algebra.Monoid.__proj__Monoid__item__unit @u0 @x2 @x5))
      (FStar.Algebra.Monoid.__proj__Monoid__item__unit @u1 @x3 @x6)))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism_unit_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_FStar.Algebra.Monoid.monoid_morphism_unit_lemma))
  :named equation_FStar.Algebra.Monoid.monoid_morphism_unit_lemma))
; fresh token
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 308 (Term_constr_id (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1)))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1))
    :qid fresh_token_FStar.Algebra.Monoid.monoid_morphism@tok))
  :named fresh_token_FStar.Algebra.Monoid.monoid_morphism@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.Monoid.monoid_morphism @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (is-FStar.Algebra.Monoid.MonoidMorphism @x1)
      (= @u2 (FStar.Algebra.Monoid.MonoidMorphism_@0 @x1))
      (= @u3 (FStar.Algebra.Monoid.MonoidMorphism_@1 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (FStar.Algebra.Monoid.monoid_morphism @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid fuel_guarded_inversion_FStar.Algebra.Monoid.monoid_morphism))
  :named fuel_guarded_inversion_FStar.Algebra.Monoid.monoid_morphism))
; interpretation_Tm_abs_abc14dcc7ce702f28e40a1deef276441
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(150,9-150,72); use=FStar.Algebra.Monoid.fst(150,9-150,72)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT (Tm_abs_abc14dcc7ce702f28e40a1deef276441 @x1 @u2 @u3 @x4 @x5 @x6 @x7 @x8) @x0)
     (Prims.eq2
      @u3
      @x4
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u3) @x4) @x5)
        (ApplyTT @x6 @x7))
       (ApplyTT @x6 @x0))
      (ApplyTT
       @x6
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u2) @x1) @x8)
         @x7)
        @x0))))
    :pattern
     ((ApplyTT (Tm_abs_abc14dcc7ce702f28e40a1deef276441 @x1 @u2 @u3 @x4 @x5 @x6 @x7 @x8) @x0))
    :qid interpretation_Tm_abs_abc14dcc7ce702f28e40a1deef276441))
  :named interpretation_Tm_abs_abc14dcc7ce702f28e40a1deef276441))
; interpretation_Tm_abs_e186ce5183bf6857c57b34e76643f714
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(150,9-150,72); use=FStar.Algebra.Monoid.fst(150,9-150,72)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_e186ce5183bf6857c57b34e76643f714 @x1 @u2 @u3 @x4 @x5 @x6 @x7) @x0)
     (Prims.l_Forall
      @u2
      @x1
      (Tm_abs_abc14dcc7ce702f28e40a1deef276441 @x1 @u2 @u3 @x4 @x5 @x6 @x0 @x7)))
    :pattern ((ApplyTT (Tm_abs_e186ce5183bf6857c57b34e76643f714 @x1 @u2 @u3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_e186ce5183bf6857c57b34e76643f714))
  :named interpretation_Tm_abs_e186ce5183bf6857c57b34e76643f714))
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! (and
   ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1))
     :pattern ((FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1))
     :qid kinding_FStar.Algebra.Monoid.monoid_morphism@tok))
   ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2))
     :qid kinding_FStar.Algebra.Monoid.monoid_morphism@tok.1))
   ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3))
     :pattern ((ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3))
     :qid kinding_FStar.Algebra.Monoid.monoid_morphism@tok.2))
   ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (IsTotFun
      (ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3) @x4))
     :pattern
      ((ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3) @x4))
     :qid kinding_FStar.Algebra.Monoid.monoid_morphism@tok.3))
   ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3) @x4)
       @x5))
     :pattern
      ((ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3) @x4)
        @x5))
     :qid kinding_FStar.Algebra.Monoid.monoid_morphism@tok.4))
   ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x2 (Tm_type @u0))
       (HasType @x3 (Tm_type @u1))
       (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))
       (HasType @x5 (FStar.Algebra.Monoid.monoid @u0 @x2))
       (HasType @x6 (FStar.Algebra.Monoid.monoid @u1 @x3)))
      (HasType (FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6) (Tm_type U_zero)))
     :pattern ((FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6))
     :qid kinding_FStar.Algebra.Monoid.monoid_morphism@tok.5)))
  :named kinding_FStar.Algebra.Monoid.monoid_morphism@tok))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(150,2-150,72); use=FStar.Algebra.Monoid.fst(150,2-150,72)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.l_Forall @u0 @x1 (Tm_abs_e186ce5183bf6857c57b34e76643f714 @x1 @u0 @u2 @x3 @x4 @x5 @x6)))
     ;; def=FStar.Algebra.Monoid.fst(150,2-150,72); use=FStar.Algebra.Monoid.fst(150,2-150,72)
     (forall ((@x7 Term) (@x8 Term))
      (! (implies
        (and (HasType @x7 @x1) (HasType @x8 @x1))
        ;; def=FStar.Algebra.Monoid.fst(150,18-150,72); use=FStar.Algebra.Monoid.fst(150,18-150,72)
        (=
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u2) @x3) @x4)
           (ApplyTT @x5 @x7))
          (ApplyTT @x5 @x8))
         (ApplyTT
          @x5
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Algebra.Monoid.__proj__Monoid__item__mult@tok @u0) @x1) @x6)
            @x7)
           @x8))))
       :qid l_quant_interp_9a72207f7eda5be8d567ba25f4672bfb.1)))
    :pattern
     ((Valid
       (Prims.l_Forall @u0 @x1 (Tm_abs_e186ce5183bf6857c57b34e76643f714 @x1 @u0 @u2 @x3 @x4 @x5 @x6))))
    :qid l_quant_interp_9a72207f7eda5be8d567ba25f4672bfb))
  :named l_quant_interp_9a72207f7eda5be8d567ba25f4672bfb))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.Monoid.MonoidMorphism_@0
      (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@0))
  :named projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.Monoid.MonoidMorphism_@1
      (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u1)
    :pattern ((FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@1))
  :named projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.Monoid.MonoidMorphism_@mult
      (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@mult))
  :named projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@mult))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.Monoid.MonoidMorphism_@unit
      (FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Algebra.Monoid.MonoidMorphism @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@unit))
  :named projection_inverse_FStar.Algebra.Monoid.MonoidMorphism_@unit))
; subterm ordering
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(153,4-153,18); use=FStar.Algebra.Monoid.fst(153,4-153,18)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.Monoid.monoid_morphism @u1 @u2 @x10 @x11 @x12 @x13 @x14))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.Monoid.MonoidMorphism @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.Monoid.monoid_morphism @u1 @u2 @x10 @x11 @x12 @x13 @x14)))
    :qid subterm_ordering_FStar.Algebra.Monoid.MonoidMorphism))
  :named subterm_ordering_FStar.Algebra.Monoid.MonoidMorphism))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism; Namespace FStar.Algebra.Monoid; Name FStar.Algebra.Monoid.MonoidMorphism; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(152,5-152,20); use=FStar.Algebra.Monoid.fst(152,5-152,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3) @x4)
       @x5)
      @x6)
     (FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.Algebra.Monoid.monoid_morphism@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       @x6))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid token_correspondence_FStar.Algebra.Monoid.monoid_morphism@tok))
  :named token_correspondence_FStar.Algebra.Monoid.monoid_morphism@tok))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(149,4-149,30); use=FStar.Algebra.Monoid.fst(149,4-149,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))
      (HasType @x5 (FStar.Algebra.Monoid.monoid @u0 @x2))
      (HasType @x6 (FStar.Algebra.Monoid.monoid @u1 @x3)))
     (HasType
      (FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6)
      Prims.prop))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism_mult_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Algebra.Monoid.monoid_morphism_mult_lemma))
  :named typing_FStar.Algebra.Monoid.monoid_morphism_mult_lemma))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_unit_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(146,4-146,30); use=FStar.Algebra.Monoid.fst(146,4-146,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))
      (HasType @x5 (FStar.Algebra.Monoid.monoid @u0 @x2))
      (HasType @x6 (FStar.Algebra.Monoid.monoid @u1 @x3)))
     (HasType
      (FStar.Algebra.Monoid.monoid_morphism_unit_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6)
      Prims.prop))
    :pattern ((FStar.Algebra.Monoid.monoid_morphism_unit_lemma @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Algebra.Monoid.monoid_morphism_unit_lemma))
  :named typing_FStar.Algebra.Monoid.monoid_morphism_unit_lemma))
; typing_Tm_abs_abc14dcc7ce702f28e40a1deef276441
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(150,9-150,72); use=FStar.Algebra.Monoid.fst(150,9-150,72)
  (forall
    ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_abs_abc14dcc7ce702f28e40a1deef276441 @x0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_abc14dcc7ce702f28e40a1deef276441 @x0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_Tm_abs_abc14dcc7ce702f28e40a1deef276441))
  :named typing_Tm_abs_abc14dcc7ce702f28e40a1deef276441))
; typing_Tm_abs_e186ce5183bf6857c57b34e76643f714
;;; Fact-ids: Name FStar.Algebra.Monoid.monoid_morphism_mult_lemma; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(150,9-150,72); use=FStar.Algebra.Monoid.fst(150,9-150,72)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_e186ce5183bf6857c57b34e76643f714 @x0 @u1 @u2 @x3 @x4 @x5 @x6)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_e186ce5183bf6857c57b34e76643f714 @x0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_e186ce5183bf6857c57b34e76643f714))
  :named typing_Tm_abs_e186ce5183bf6857c57b34e76643f714))
(push) ;; push{1
; universe local constant
(declare-fun uu___125 () Universe)
; universe local constant
(declare-fun uu___126 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (f: (_: a -> b))
;   (ma: FStar.Algebra.Monoid.monoid a)
;   (mb: FStar.Algebra.Monoid.monoid b).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.Algebra.Monoid.monoid_morphism f ma mb)).
;     FStar.Algebra.Monoid.monoid_morphism_unit_lemma f ma mb /\
;     FStar.Algebra.Monoid.monoid_morphism_mult_lemma f ma mb /\
;     (forall (pure_result: FStar.Algebra.Monoid.monoid_morphism f ma mb). p pure_result) ==>
;     FStar.Algebra.Monoid.monoid_morphism_unit_lemma f ma mb /\
;     (forall (any_result: Prims.unit).
;         FStar.Algebra.Monoid.monoid_morphism_mult_lemma f ma mb /\
;         (forall (any_result: Prims.unit) (any_result: FStar.Algebra.Monoid.monoid_morphism f ma mb).
;             any_result == FStar.Algebra.Monoid.MonoidMorphism () () ==>
;             (forall (return_val: FStar.Algebra.Monoid.monoid_morphism f ma mb).
;                 return_val == any_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intro_monoid_morphism’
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
       (HasType @x0 (Tm_type uu___125))
       (HasType @x1 (Tm_type uu___126))
       (HasType @x2 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 uu___125 uu___126))
       (HasType @x3 (FStar.Algebra.Monoid.monoid uu___125 @x0))
       (HasType @x4 (FStar.Algebra.Monoid.monoid uu___126 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType
           @x5
           (Prims.pure_post
            U_zero
            (FStar.Algebra.Monoid.monoid_morphism uu___125 uu___126 @x0 @x1 @x2 @x3 @x4)))
          ;; def=FStar.Algebra.Monoid.fst(160,15-160,49); use=FStar.Algebra.Monoid.fst(163,2-163,22)
          (Valid
           ;; def=FStar.Algebra.Monoid.fst(160,15-160,49); use=FStar.Algebra.Monoid.fst(163,2-163,22)
           (FStar.Algebra.Monoid.monoid_morphism_unit_lemma uu___125 uu___126 @x0 @x1 @x2 @x3 @x4))
          ;; def=FStar.Algebra.Monoid.fst(160,53-160,87); use=FStar.Algebra.Monoid.fst(163,2-163,22)
          (Valid
           ;; def=FStar.Algebra.Monoid.fst(160,53-160,87); use=FStar.Algebra.Monoid.fst(163,2-163,22)
           (FStar.Algebra.Monoid.monoid_morphism_mult_lemma uu___125 uu___126 @x0 @x1 @x2 @x3 @x4))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(163,2-163,22)
          (forall ((@x6 Term))
           (! (implies
             (or
              label_1
              (HasType
               @x6
               (FStar.Algebra.Monoid.monoid_morphism uu___125 uu___126 @x0 @x1 @x2 @x3 @x4)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(163,2-163,22)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(163,2-163,22)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(163,2-163,22)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(163,2-163,22)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.Monoid.fst(163,2-163,22)
         (and
          ;; def=FStar.Algebra.Monoid.fst(154,16-154,52); use=FStar.Algebra.Monoid.fst(163,17-163,19)
          (or
           label_2
           ;; def=FStar.Algebra.Monoid.fst(154,16-154,52); use=FStar.Algebra.Monoid.fst(163,17-163,19)
           (Valid
            ;; def=FStar.Algebra.Monoid.fst(154,16-154,52); use=FStar.Algebra.Monoid.fst(163,17-163,19)
            (FStar.Algebra.Monoid.monoid_morphism_unit_lemma uu___125 uu___126 @x0 @x1 @x2 @x3 @x4)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.Monoid.fst(163,2-163,22)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 Prims.unit)
             ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.Monoid.fst(163,2-163,22)
             (and
              ;; def=FStar.Algebra.Monoid.fst(155,16-155,52); use=FStar.Algebra.Monoid.fst(163,20-163,22)
              (or
               label_3
               ;; def=FStar.Algebra.Monoid.fst(155,16-155,52); use=FStar.Algebra.Monoid.fst(163,20-163,22)
               (Valid
                ;; def=FStar.Algebra.Monoid.fst(155,16-155,52); use=FStar.Algebra.Monoid.fst(163,20-163,22)
                (FStar.Algebra.Monoid.monoid_morphism_mult_lemma
                 uu___125
                 uu___126
                 @x0
                 @x1
                 @x2
                 @x3
                 @x4)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.Monoid.fst(163,2-163,22)
              (forall ((@x7 Term))
               (! (implies
                 (HasType @x7 Prims.unit)
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.Monoid.fst(163,2-163,22)
                 (forall ((@x8 Term))
                  (! (implies
                    (and
                     (HasType
                      @x8
                      (FStar.Algebra.Monoid.monoid_morphism uu___125 uu___126 @x0 @x1 @x2 @x3 @x4))
                     ;; def=FStar.Algebra.Monoid.fst(159,9-163,22); use=FStar.Algebra.Monoid.fst(163,2-163,22)
                     (=
                      @x8
                      (FStar.Algebra.Monoid.MonoidMorphism
                       uu___125
                       uu___126
                       @x0
                       @x1
                       @x2
                       @x3
                       @x4
                       Tm_unit
                       Tm_unit)))
                    ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType
                         @x9
                         (FStar.Algebra.Monoid.monoid_morphism uu___125 uu___126 @x0 @x1 @x2 @x3 @x4))
                        ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                        (= @x9 @x8))
                       ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                       (Valid
                        ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                        (ApplyTT @x5 @x9)))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.Monoid.intro_monoid_morphism, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Algebra.Monoid.embed_nat_int (Term) Term)
(declare-fun FStar.Algebra.Monoid.embed_nat_int@tok () Term)
(declare-fun FStar.Algebra.Monoid.int_plus_monoid (Dummy_sort) Term)
(declare-fun FStar.Algebra.Monoid.intro_monoid (Universe Term Term Term) Term)
(declare-fun FStar.Algebra.Monoid.nat_plus_monoid (Dummy_sort) Term)
(declare-fun Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 () Term)
; x: nat -> y: nat -> nat
(declare-fun Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba () Term)
; n: nat -> int
(declare-fun Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb () Term)
(declare-fun Tm_refine_1e0896fa7cf5cb103749647619999e3b (Universe Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.Monoid.int_plus_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Addition@tok))
  :named @kick_partial_app_e6040789326ec4b020bc6baa631c67f4))
; interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba
;;; Fact-ids: Name FStar.Algebra.Monoid.nat_plus_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(60,17-60,27); use=FStar.Algebra.Monoid.fst(60,17-60,27)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba)
     (and
      ;; def=FStar.Algebra.Monoid.fst(60,17-60,27); use=FStar.Algebra.Monoid.fst(60,17-60,27)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.nat) (HasType @x2 Prims.nat))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.nat))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.Monoid.fst(60,17-60,27); use=FStar.Algebra.Monoid.fst(60,17-60,27)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
; interpretation_Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb
;;; Fact-ids: Name FStar.Algebra.Monoid.embed_nat_int; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(165,21-165,31); use=FStar.Algebra.Monoid.fst(165,21-165,31)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb)
     (and
      ;; def=FStar.Algebra.Monoid.fst(165,21-165,31); use=FStar.Algebra.Monoid.fst(165,21-165,31)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Prims.int))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb))
; Equation for FStar.Algebra.Monoid.embed_nat_int
;;; Fact-ids: Name FStar.Algebra.Monoid.embed_nat_int; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(165,4-165,17); use=FStar.Algebra.Monoid.fst(165,4-165,17)
  (forall ((@x0 Term))
   (! (= (FStar.Algebra.Monoid.embed_nat_int @x0) @x0)
    :pattern ((FStar.Algebra.Monoid.embed_nat_int @x0))
    :qid equation_FStar.Algebra.Monoid.embed_nat_int))
  :named equation_FStar.Algebra.Monoid.embed_nat_int))
; Equation for FStar.Algebra.Monoid.int_plus_monoid
;;; Fact-ids: Name FStar.Algebra.Monoid.int_plus_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(63,4-63,19); use=FStar.Algebra.Monoid.fst(63,4-63,19)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Algebra.Monoid.fst(63,4-63,19); use=FStar.Algebra.Monoid.fst(63,4-63,19)
     (FStar.Algebra.Monoid.int_plus_monoid @u0)
     (FStar.Algebra.Monoid.intro_monoid U_zero Prims.int (BoxInt 0) Prims.op_Addition@tok))
    :pattern
     (;; def=FStar.Algebra.Monoid.fst(63,4-63,19); use=FStar.Algebra.Monoid.fst(63,4-63,19)
      (FStar.Algebra.Monoid.int_plus_monoid @u0))
    :qid equation_FStar.Algebra.Monoid.int_plus_monoid))
  :named equation_FStar.Algebra.Monoid.int_plus_monoid))
; Equation for FStar.Algebra.Monoid.intro_monoid
;;; Fact-ids: Name FStar.Algebra.Monoid.intro_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(49,4-49,16); use=FStar.Algebra.Monoid.fst(49,4-49,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.Monoid.intro_monoid @u0 @x1 @x2 @x3)
     (FStar.Algebra.Monoid.Monoid @u0 @x1 @x2 @x3 Tm_unit Tm_unit Tm_unit))
    :pattern ((FStar.Algebra.Monoid.intro_monoid @u0 @x1 @x2 @x3))
    :qid equation_FStar.Algebra.Monoid.intro_monoid))
  :named equation_FStar.Algebra.Monoid.intro_monoid))
; Equation for FStar.Algebra.Monoid.nat_plus_monoid
;;; Fact-ids: Name FStar.Algebra.Monoid.nat_plus_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(59,4-59,19); use=FStar.Algebra.Monoid.fst(59,4-59,19)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Algebra.Monoid.fst(59,4-59,19); use=FStar.Algebra.Monoid.fst(59,4-59,19)
     (FStar.Algebra.Monoid.nat_plus_monoid @u0)
     (FStar.Algebra.Monoid.intro_monoid
      U_zero
      Prims.nat
      (BoxInt 0)
      Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76))
    :pattern
     (;; def=FStar.Algebra.Monoid.fst(59,4-59,19); use=FStar.Algebra.Monoid.fst(59,4-59,19)
      (FStar.Algebra.Monoid.nat_plus_monoid @u0))
    :qid equation_FStar.Algebra.Monoid.nat_plus_monoid))
  :named equation_FStar.Algebra.Monoid.nat_plus_monoid))
; function token typing
;;; Fact-ids: Name FStar.Algebra.Monoid.embed_nat_int; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(165,4-165,17); use=FStar.Algebra.Monoid.fst(165,4-165,17)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType FStar.Algebra.Monoid.embed_nat_int@tok Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb))
     ;; def=FStar.Algebra.Monoid.fst(165,4-165,17); use=FStar.Algebra.Monoid.fst(165,4-165,17)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT FStar.Algebra.Monoid.embed_nat_int@tok @x1)
        (FStar.Algebra.Monoid.embed_nat_int @x1))
       :pattern ((FStar.Algebra.Monoid.embed_nat_int @x1))
       :qid function_token_typing_FStar.Algebra.Monoid.embed_nat_int.1)))
    :pattern ((ApplyTT @x0 FStar.Algebra.Monoid.embed_nat_int@tok))
    :qid function_token_typing_FStar.Algebra.Monoid.embed_nat_int))
  :named function_token_typing_FStar.Algebra.Monoid.embed_nat_int))
; haseq for Tm_refine_1e0896fa7cf5cb103749647619999e3b
;;; Fact-ids: Name FStar.Algebra.Monoid.intro_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(50,9-50,19); use=FStar.Algebra.Monoid.fst(50,9-50,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1e0896fa7cf5cb103749647619999e3b @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (FStar.Algebra.Monoid.monoid @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_1e0896fa7cf5cb103749647619999e3b @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_1e0896fa7cf5cb103749647619999e3b))
  :named haseqTm_refine_1e0896fa7cf5cb103749647619999e3b))
; interpretation_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76
;;; Fact-ids: Name FStar.Algebra.Monoid.nat_plus_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(60,30-60,35); use=FStar.Algebra.Monoid.fst(60,30-60,35)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 @x0) @x1)
     (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 @x0) @x1))
    :qid interpretation_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76))
  :named interpretation_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76))
; kinding_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba
;;; Fact-ids: Name FStar.Algebra.Monoid.nat_plus_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! (HasType Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba (Tm_type U_zero))
  :named kinding_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
; kinding_Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb
;;; Fact-ids: Name FStar.Algebra.Monoid.embed_nat_int; Namespace FStar.Algebra.Monoid
(assert
 (! (HasType Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb (Tm_type U_zero))
  :named kinding_Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.Monoid.intro_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(50,9-50,19); use=FStar.Algebra.Monoid.fst(50,9-50,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1e0896fa7cf5cb103749647619999e3b @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Algebra.Monoid.monoid @u2 @x3))
      ;; def=FStar.Algebra.Monoid.fst(52,24-52,44); use=FStar.Algebra.Monoid.fst(52,24-52,44)
      (= (FStar.Algebra.Monoid.__proj__Monoid__item__unit @u2 @x3 @x1) @x4)
      ;; def=FStar.Algebra.Monoid.fst(52,48-52,71); use=FStar.Algebra.Monoid.fst(52,48-52,71)
      (= (FStar.Algebra.Monoid.__proj__Monoid__item__mult @u2 @x3 @x1) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1e0896fa7cf5cb103749647619999e3b @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_1e0896fa7cf5cb103749647619999e3b))
  :named refinement_interpretation_Tm_refine_1e0896fa7cf5cb103749647619999e3b))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.Monoid.intro_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(50,9-50,19); use=FStar.Algebra.Monoid.fst(50,9-50,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_1e0896fa7cf5cb103749647619999e3b @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1e0896fa7cf5cb103749647619999e3b @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1e0896fa7cf5cb103749647619999e3b))
  :named refinement_kinding_Tm_refine_1e0896fa7cf5cb103749647619999e3b))
; Name-token correspondence
;;; Fact-ids: Name FStar.Algebra.Monoid.embed_nat_int; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(165,4-165,17); use=FStar.Algebra.Monoid.fst(165,4-165,17)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT FStar.Algebra.Monoid.embed_nat_int@tok @x0)
     (FStar.Algebra.Monoid.embed_nat_int @x0))
    :pattern ((ApplyTT FStar.Algebra.Monoid.embed_nat_int@tok @x0))
    :qid token_correspondence_FStar.Algebra.Monoid.embed_nat_int))
  :named token_correspondence_FStar.Algebra.Monoid.embed_nat_int))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.embed_nat_int; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(165,4-165,17); use=FStar.Algebra.Monoid.fst(165,4-165,17)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.Algebra.Monoid.embed_nat_int @x0) Prims.int))
    :pattern ((FStar.Algebra.Monoid.embed_nat_int @x0))
    :qid typing_FStar.Algebra.Monoid.embed_nat_int))
  :named typing_FStar.Algebra.Monoid.embed_nat_int))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.int_plus_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(63,4-63,19); use=FStar.Algebra.Monoid.fst(63,4-63,19)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (FStar.Algebra.Monoid.int_plus_monoid @u0)
     (FStar.Algebra.Monoid.monoid U_zero Prims.int))
    :pattern ((FStar.Algebra.Monoid.int_plus_monoid @u0))
    :qid typing_FStar.Algebra.Monoid.int_plus_monoid))
  :named typing_FStar.Algebra.Monoid.int_plus_monoid))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.intro_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(49,4-49,16); use=FStar.Algebra.Monoid.fst(49,4-49,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(51,15-51,45)
      (Valid
       ;; def=FStar.Algebra.Monoid.fst(51,15-51,45); use=FStar.Algebra.Monoid.fst(51,15-51,45)
       (FStar.Algebra.Monoid.right_unitality_lemma @u0 @x1 @x2 @x3))
      ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(51,49-51,78)
      (Valid
       ;; def=FStar.Algebra.Monoid.fst(51,49-51,78); use=FStar.Algebra.Monoid.fst(51,49-51,78)
       (FStar.Algebra.Monoid.left_unitality_lemma @u0 @x1 @x2 @x3))
      ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(51,82-51,108)
      (Valid
       ;; def=FStar.Algebra.Monoid.fst(51,82-51,108); use=FStar.Algebra.Monoid.fst(51,82-51,108)
       (FStar.Algebra.Monoid.associativity_lemma @u0 @x1 @x3))
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType
      (FStar.Algebra.Monoid.intro_monoid @u0 @x1 @x2 @x3)
      (Tm_refine_1e0896fa7cf5cb103749647619999e3b @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Algebra.Monoid.intro_monoid @u0 @x1 @x2 @x3))
    :qid typing_FStar.Algebra.Monoid.intro_monoid))
  :named typing_FStar.Algebra.Monoid.intro_monoid))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.nat_plus_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(59,4-59,19); use=FStar.Algebra.Monoid.fst(59,4-59,19)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (FStar.Algebra.Monoid.nat_plus_monoid @u0)
     (FStar.Algebra.Monoid.monoid U_zero Prims.nat))
    :pattern ((FStar.Algebra.Monoid.nat_plus_monoid @u0))
    :qid typing_FStar.Algebra.Monoid.nat_plus_monoid))
  :named typing_FStar.Algebra.Monoid.nat_plus_monoid))
; typing_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76
;;; Fact-ids: Name FStar.Algebra.Monoid.nat_plus_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! (HasType Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba)
  :named typing_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.Algebra.Monoid.embed_nat_int@tok))
  :named @kick_partial_app_5614cdb00a16a2f52895ec363967958d))

; Encoding query formula : FStar.Algebra.Monoid.monoid_morphism_unit_lemma FStar.Algebra.Monoid.embed_nat_int
;   FStar.Algebra.Monoid.nat_plus_monoid
;   FStar.Algebra.Monoid.int_plus_monoid /\
; FStar.Algebra.Monoid.monoid_morphism_mult_lemma FStar.Algebra.Monoid.embed_nat_int
;   FStar.Algebra.Monoid.nat_plus_monoid
;   FStar.Algebra.Monoid.int_plus_monoid
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let uu___0’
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
   ;; def=FStar.Algebra.Monoid.fst(160,14-160,88); use=FStar.Algebra.Monoid.fst(166,8-166,29)
   (and
    ;; def=FStar.Algebra.Monoid.fst(160,15-160,49); use=FStar.Algebra.Monoid.fst(166,8-166,29)
    (or
     label_1
     ;; def=FStar.Algebra.Monoid.fst(160,15-160,49); use=FStar.Algebra.Monoid.fst(166,8-166,29)
     (Valid
      ;; def=FStar.Algebra.Monoid.fst(160,15-160,49); use=FStar.Algebra.Monoid.fst(166,8-166,29)
      (FStar.Algebra.Monoid.monoid_morphism_unit_lemma
       U_zero
       U_zero
       Prims.nat
       Prims.int
       FStar.Algebra.Monoid.embed_nat_int@tok
       (FStar.Algebra.Monoid.nat_plus_monoid Dummy_value)
       (FStar.Algebra.Monoid.int_plus_monoid Dummy_value))))
    ;; def=FStar.Algebra.Monoid.fst(160,53-160,87); use=FStar.Algebra.Monoid.fst(166,8-166,29)
    (or
     label_2
     ;; def=FStar.Algebra.Monoid.fst(160,53-160,87); use=FStar.Algebra.Monoid.fst(166,8-166,29)
     (Valid
      ;; def=FStar.Algebra.Monoid.fst(160,53-160,87); use=FStar.Algebra.Monoid.fst(166,8-166,29)
      (FStar.Algebra.Monoid.monoid_morphism_mult_lemma
       U_zero
       U_zero
       Prims.nat
       Prims.int
       FStar.Algebra.Monoid.embed_nat_int@tok
       (FStar.Algebra.Monoid.nat_plus_monoid Dummy_value)
       (FStar.Algebra.Monoid.int_plus_monoid Dummy_value))))))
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

; QUERY ID: (FStar.Algebra.Monoid.uu___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Algebra.Monoid.conjunction_monoid (Dummy_sort) Term)
(declare-fun FStar.Algebra.Monoid.disjunction_monoid (Dummy_sort) Term)
(declare-fun FStar.Algebra.Monoid.neg (Term) Term)
(declare-fun FStar.Algebra.Monoid.neg@tok () Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_not (Term) Term)
(declare-fun Tm_abs_ddb88df5ee4a7154feb950cac7545c82 () Term)
(declare-fun Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13 () Term)
; p: prop -> prop
(declare-fun Tm_arrow_3b3013dcddf547a7e548952439e4de68 () Term)
; interpretation_Tm_arrow_3b3013dcddf547a7e548952439e4de68
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,15-194,27); use=Prims.fst(194,15-194,27)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_3b3013dcddf547a7e548952439e4de68)
     (and
      ;; def=Prims.fst(194,15-194,27); use=Prims.fst(194,15-194,27)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.prop) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Prims_interpretation_Tm_arrow_3b3013dcddf547a7e548952439e4de68.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_3b3013dcddf547a7e548952439e4de68))
    :qid Prims_interpretation_Tm_arrow_3b3013dcddf547a7e548952439e4de68))
  :named Prims_interpretation_Tm_arrow_3b3013dcddf547a7e548952439e4de68))
; Equation for FStar.Algebra.Monoid.neg
;;; Fact-ids: Name FStar.Algebra.Monoid.neg; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(168,4-168,7); use=FStar.Algebra.Monoid.fst(168,4-168,7)
  (forall ((@x0 Term))
   (! (= (FStar.Algebra.Monoid.neg @x0) (Prims.l_not @x0))
    :pattern ((FStar.Algebra.Monoid.neg @x0))
    :qid defn_equation_FStar.Algebra.Monoid.neg))
  :named defn_equation_FStar.Algebra.Monoid.neg))
; Equation for FStar.Algebra.Monoid.conjunction_monoid
;;; Fact-ids: Name FStar.Algebra.Monoid.conjunction_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(69,4-69,22); use=FStar.Algebra.Monoid.fst(69,4-69,22)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Algebra.Monoid.fst(69,4-69,22); use=FStar.Algebra.Monoid.fst(69,4-69,22)
     (FStar.Algebra.Monoid.conjunction_monoid @u0)
     (FStar.Algebra.Monoid.intro_monoid
      U_zero
      Prims.prop
      (FStar.Pervasives.singleton U_zero Prims.prop Prims.l_True)
      Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13))
    :pattern
     (;; def=FStar.Algebra.Monoid.fst(69,4-69,22); use=FStar.Algebra.Monoid.fst(69,4-69,22)
      (FStar.Algebra.Monoid.conjunction_monoid @u0))
    :qid equation_FStar.Algebra.Monoid.conjunction_monoid))
  :named equation_FStar.Algebra.Monoid.conjunction_monoid))
; Equation for FStar.Algebra.Monoid.disjunction_monoid
;;; Fact-ids: Name FStar.Algebra.Monoid.disjunction_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(97,4-97,22); use=FStar.Algebra.Monoid.fst(97,4-97,22)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Algebra.Monoid.fst(97,4-97,22); use=FStar.Algebra.Monoid.fst(97,4-97,22)
     (FStar.Algebra.Monoid.disjunction_monoid @u0)
     (FStar.Algebra.Monoid.intro_monoid
      U_zero
      Prims.prop
      (FStar.Pervasives.singleton U_zero Prims.prop Prims.l_False)
      Tm_abs_ddb88df5ee4a7154feb950cac7545c82))
    :pattern
     (;; def=FStar.Algebra.Monoid.fst(97,4-97,22); use=FStar.Algebra.Monoid.fst(97,4-97,22)
      (FStar.Algebra.Monoid.disjunction_monoid @u0))
    :qid equation_FStar.Algebra.Monoid.disjunction_monoid))
  :named equation_FStar.Algebra.Monoid.disjunction_monoid))
; Equation for FStar.Algebra.Monoid.neg
;;; Fact-ids: Name FStar.Algebra.Monoid.neg; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(168,4-168,7); use=FStar.Algebra.Monoid.fst(168,4-168,7)
  (forall ((@x0 Term))
   (! (=
     (Valid (FStar.Algebra.Monoid.neg @x0))
     ;; def=FStar.Algebra.Monoid.fst(168,26-168,28); use=FStar.Algebra.Monoid.fst(168,26-168,28)
     (not
      ;; def=FStar.Algebra.Monoid.fst(168,9-168,10); use=FStar.Algebra.Monoid.fst(168,27-168,28)
      (Valid
       ;; def=FStar.Algebra.Monoid.fst(168,9-168,10); use=FStar.Algebra.Monoid.fst(168,27-168,28)
       @x0)))
    :pattern ((FStar.Algebra.Monoid.neg @x0))
    :qid equation_FStar.Algebra.Monoid.neg))
  :named equation_FStar.Algebra.Monoid.neg))
; Equation for Prims.l_not
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (= (Prims.l_not @x0) (Prims.l_imp @x0 Prims.l_False))
    :pattern ((Prims.l_not @x0))
    :qid equation_Prims.l_not))
  :named equation_Prims.l_not))
; function token typing
;;; Fact-ids: Name FStar.Algebra.Monoid.neg; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(168,4-168,7); use=FStar.Algebra.Monoid.fst(168,4-168,7)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.Algebra.Monoid.neg@tok Tm_arrow_3b3013dcddf547a7e548952439e4de68))
     ;; def=FStar.Algebra.Monoid.fst(168,4-168,7); use=FStar.Algebra.Monoid.fst(168,4-168,7)
     (forall ((@x1 Term))
      (! (= (ApplyTT FStar.Algebra.Monoid.neg@tok @x1) (FStar.Algebra.Monoid.neg @x1))
       :pattern ((FStar.Algebra.Monoid.neg @x1))
       :qid function_token_typing_FStar.Algebra.Monoid.neg.1)))
    :pattern ((ApplyTT @x0 FStar.Algebra.Monoid.neg@tok))
    :qid function_token_typing_FStar.Algebra.Monoid.neg))
  :named function_token_typing_FStar.Algebra.Monoid.neg))
; interpretation_Tm_abs_ddb88df5ee4a7154feb950cac7545c82
;;; Fact-ids: Name FStar.Algebra.Monoid.disjunction_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(99,33-99,39); use=FStar.Algebra.Monoid.fst(99,33-99,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Tm_abs_ddb88df5ee4a7154feb950cac7545c82 @x0) @x1) (Prims.l_or @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_ddb88df5ee4a7154feb950cac7545c82 @x0) @x1))
    :qid interpretation_Tm_abs_ddb88df5ee4a7154feb950cac7545c82))
  :named interpretation_Tm_abs_ddb88df5ee4a7154feb950cac7545c82))
; interpretation_Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13
;;; Fact-ids: Name FStar.Algebra.Monoid.conjunction_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(71,33-71,39); use=FStar.Algebra.Monoid.fst(71,33-71,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13 @x0) @x1) (Prims.l_and @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13 @x0) @x1))
    :qid interpretation_Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13))
  :named interpretation_Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13))
; kinding_Tm_arrow_3b3013dcddf547a7e548952439e4de68
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! (HasType Tm_arrow_3b3013dcddf547a7e548952439e4de68 (Tm_type U_zero))
  :named kinding_Tm_arrow_3b3013dcddf547a7e548952439e4de68))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; not interpretation
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! (forall ((@x0 Term))
   (! (iff (not (Valid @x0)) (Valid (Prims.l_not @x0)))
    :pattern ((Prims.l_not @x0))
    :qid l_not-interp))
  :named l_not-interp))
; Name-token correspondence
;;; Fact-ids: Name FStar.Algebra.Monoid.neg; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(168,4-168,7); use=FStar.Algebra.Monoid.fst(168,4-168,7)
  (forall ((@x0 Term))
   (! (= (ApplyTT FStar.Algebra.Monoid.neg@tok @x0) (FStar.Algebra.Monoid.neg @x0))
    :pattern ((ApplyTT FStar.Algebra.Monoid.neg@tok @x0))
    :qid token_correspondence_FStar.Algebra.Monoid.neg))
  :named token_correspondence_FStar.Algebra.Monoid.neg))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.conjunction_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(69,4-69,22); use=FStar.Algebra.Monoid.fst(69,4-69,22)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (FStar.Algebra.Monoid.conjunction_monoid @u0)
     (FStar.Algebra.Monoid.monoid U_zero Prims.prop))
    :pattern ((FStar.Algebra.Monoid.conjunction_monoid @u0))
    :qid typing_FStar.Algebra.Monoid.conjunction_monoid))
  :named typing_FStar.Algebra.Monoid.conjunction_monoid))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.disjunction_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(97,4-97,22); use=FStar.Algebra.Monoid.fst(97,4-97,22)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (FStar.Algebra.Monoid.disjunction_monoid @u0)
     (FStar.Algebra.Monoid.monoid U_zero Prims.prop))
    :pattern ((FStar.Algebra.Monoid.disjunction_monoid @u0))
    :qid typing_FStar.Algebra.Monoid.disjunction_monoid))
  :named typing_FStar.Algebra.Monoid.disjunction_monoid))
; free var typing
;;; Fact-ids: Name FStar.Algebra.Monoid.neg; Namespace FStar.Algebra.Monoid
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(168,4-168,7); use=FStar.Algebra.Monoid.fst(168,4-168,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (FStar.Algebra.Monoid.neg @x0) Prims.prop))
    :pattern ((FStar.Algebra.Monoid.neg @x0))
    :qid typing_FStar.Algebra.Monoid.neg))
  :named typing_FStar.Algebra.Monoid.neg))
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
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.l_not @x0) Prims.prop))
    :pattern ((Prims.l_not @x0))
    :qid typing_Prims.l_not))
  :named typing_Prims.l_not))
; typing_Tm_abs_ddb88df5ee4a7154feb950cac7545c82
;;; Fact-ids: Name FStar.Algebra.Monoid.disjunction_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! (HasType Tm_abs_ddb88df5ee4a7154feb950cac7545c82 Tm_arrow_ff675e7e03481b1254271b87c64a15e2)
  :named typing_Tm_abs_ddb88df5ee4a7154feb950cac7545c82))
; typing_Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13
;;; Fact-ids: Name FStar.Algebra.Monoid.conjunction_monoid; Namespace FStar.Algebra.Monoid
(assert
 (! (HasType Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13 Tm_arrow_ff675e7e03481b1254271b87c64a15e2)
  :named typing_Tm_abs_e65ace1bc8eb1d9d57f576db9701fb13))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_8b128f49a619f29f34208beddce7bb07 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(172,37-172,77); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_8b128f49a619f29f34208beddce7bb07 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8b128f49a619f29f34208beddce7bb07 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8b128f49a619f29f34208beddce7bb07))
  :named refinement_kinding_Tm_refine_8b128f49a619f29f34208beddce7bb07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(172,37-172,77); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8b128f49a619f29f34208beddce7bb07 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Algebra.Monoid.fst(172,43-172,77); use=Prims.fst(422,7-422,10)
           (=
            (FStar.Algebra.Monoid.neg (Prims.l_and @x2 @x3))
            (Prims.l_or (FStar.Algebra.Monoid.neg @x2) (FStar.Algebra.Monoid.neg @x3))))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_8b128f49a619f29f34208beddce7bb07.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8b128f49a619f29f34208beddce7bb07 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_8b128f49a619f29f34208beddce7bb07))
  :named refinement_interpretation_Tm_refine_8b128f49a619f29f34208beddce7bb07))
; haseq for Tm_refine_8b128f49a619f29f34208beddce7bb07
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(172,37-172,77); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8b128f49a619f29f34208beddce7bb07 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8b128f49a619f29f34208beddce7bb07 @x0 @x1))))
    :qid haseqTm_refine_8b128f49a619f29f34208beddce7bb07))
  :named haseqTm_refine_8b128f49a619f29f34208beddce7bb07))
; p: prop -> q: prop -> Lemma (ensures neg (p /\ q) == (neg p \/ neg q))
(declare-fun Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b () Term)
; kinding_Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b (Tm_type U_zero))
  :named kinding_Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(172,29-172,77); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b))
    :qid FStar.Algebra.Monoid_pre_typing_Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b))
  :named FStar.Algebra.Monoid_pre_typing_Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b))
; interpretation_Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(172,29-172,77); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b)
     (and
      ;; def=FStar.Algebra.Monoid.fst(172,29-172,77); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.prop) (HasType @x2 Prims.prop))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_8b128f49a619f29f34208beddce7bb07 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.Monoid.fst(172,29-172,77); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.prop) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.Algebra.Monoid.neg@tok))
  :named @kick_partial_app_6b27e662a11efbd3928295a48c91c654))

; Encoding query formula : ~(FStar.Algebra.Monoid.neg Prims.l_True) /\
; (forall (pure_result: Prims.unit).
;     ~(FStar.Algebra.Monoid.neg Prims.l_True) ==>
;     (forall (pure_result: Prims.unit).
;         (~(FStar.Algebra.Monoid.neg Prims.l_True) <==>
;           FStar.Algebra.Monoid.neg Prims.l_True == Prims.l_False) ==>
;         (forall (p: Prims.prop) (q: Prims.prop).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post Prims.unit).
;               (forall (pure_result: Prims.unit).
;                   FStar.Algebra.Monoid.neg (p /\ q) ==
;                   (FStar.Algebra.Monoid.neg p \/ FStar.Algebra.Monoid.neg q) ==>
;                   p pure_result) ==>
;               (FStar.Algebra.Monoid.neg (p /\ q) <==>
;                 FStar.Algebra.Monoid.neg p \/ FStar.Algebra.Monoid.neg q) /\
;               (forall (pure_result: Prims.unit).
;                   (FStar.Algebra.Monoid.neg (p /\ q) <==>
;                     FStar.Algebra.Monoid.neg p \/ FStar.Algebra.Monoid.neg q) ==>
;                   (forall (pure_result: Prims.unit).
;                       ((FStar.Algebra.Monoid.neg (p /\ q) <==>
;                           FStar.Algebra.Monoid.neg p \/ FStar.Algebra.Monoid.neg q) <==>
;                         FStar.Algebra.Monoid.neg (p /\ q) ==
;                         (FStar.Algebra.Monoid.neg p \/ FStar.Algebra.Monoid.neg q)) ==>
;                       p pure_result))) /\
;         (forall (any_result:
;             (p: Prims.prop -> q: Prims.prop
;                 -> FStar.Pervasives.Lemma
;                   (ensures
;                     FStar.Algebra.Monoid.neg (p /\ q) ==
;                     (FStar.Algebra.Monoid.neg p \/ FStar.Algebra.Monoid.neg q))))
;             (pure_result: Prims.unit).
;             (forall (x: Prims.prop) (y: Prims.prop).
;                 FStar.Algebra.Monoid.neg (x /\ y) ==
;                 (FStar.Algebra.Monoid.neg x \/ FStar.Algebra.Monoid.neg y)) ==>
;             FStar.Algebra.Monoid.monoid_morphism_unit_lemma FStar.Algebra.Monoid.neg
;               FStar.Algebra.Monoid.conjunction_monoid
;               FStar.Algebra.Monoid.disjunction_monoid /\
;             FStar.Algebra.Monoid.monoid_morphism_mult_lemma FStar.Algebra.Monoid.neg
;               FStar.Algebra.Monoid.conjunction_monoid
;               FStar.Algebra.Monoid.disjunction_monoid)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let uu___1’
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
   ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(170,2-170,8)
   (and
    ;; def=FStar.Algebra.Monoid.fst(170,10-170,18); use=FStar.Algebra.Monoid.fst(170,2-170,8)
    (or
     label_1
     ;; def=FStar.Algebra.Monoid.fst(170,10-170,18); use=FStar.Algebra.Monoid.fst(170,2-170,8)
     (not
      ;; def=FStar.Algebra.Monoid.fst(170,10-170,18); use=FStar.Algebra.Monoid.fst(170,2-170,8)
      (Valid
       ;; def=FStar.Algebra.Monoid.fst(170,10-170,18); use=FStar.Algebra.Monoid.fst(170,2-170,8)
       (FStar.Algebra.Monoid.neg Prims.l_True))))
    ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(170,2-170,8)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.unit)
        ;; def=FStar.Algebra.Monoid.fst(170,10-170,18); use=FStar.Algebra.Monoid.fst(170,2-170,8)
        (not
         ;; def=FStar.Algebra.Monoid.fst(170,10-170,18); use=FStar.Algebra.Monoid.fst(170,2-170,8)
         (Valid
          ;; def=FStar.Algebra.Monoid.fst(170,10-170,18); use=FStar.Algebra.Monoid.fst(170,2-170,8)
          (FStar.Algebra.Monoid.neg Prims.l_True))))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(171,10-171,15)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.unit)
           ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=FStar.Algebra.Monoid.fst(171,10-171,15)
           (iff
            ;; def=FStar.Algebra.Monoid.fst(171,16-171,26); use=FStar.Algebra.Monoid.fst(171,10-171,15)
            (not
             ;; def=FStar.Algebra.Monoid.fst(171,16-171,26); use=FStar.Algebra.Monoid.fst(171,10-171,15)
             (Valid
              ;; def=FStar.Algebra.Monoid.fst(171,16-171,26); use=FStar.Algebra.Monoid.fst(171,10-171,15)
              (FStar.Algebra.Monoid.neg Prims.l_True)))
            ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=FStar.Algebra.Monoid.fst(171,10-171,15)
            (= (FStar.Algebra.Monoid.neg Prims.l_True) Prims.l_False)))
          ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
          (and
           (forall ((@x2 Term) (@x3 Term))
            (! (implies
              (and (HasType @x2 Prims.prop) (HasType @x3 Prims.prop))
              ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (Prims.pure_post U_zero Prims.unit))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(173,4-174,49)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (or label_2 (HasType @x5 Prims.unit))
                      ;; def=FStar.Algebra.Monoid.fst(172,43-172,77); use=FStar.Algebra.Monoid.fst(173,4-174,49)
                      (or
                       label_3
                       ;; def=FStar.Algebra.Monoid.fst(172,43-172,77); use=FStar.Algebra.Monoid.fst(173,4-174,49)
                       (=
                        (FStar.Algebra.Monoid.neg (Prims.l_and @x2 @x3))
                        (Prims.l_or (FStar.Algebra.Monoid.neg @x2) (FStar.Algebra.Monoid.neg @x3)))))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(173,4-174,49)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(173,4-174,49)
                      (ApplyTT @x4 @x5)))
                    :pattern
                     (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(173,4-174,49)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(173,4-174,49)
                       (ApplyTT @x4 @x5)))
                    :qid @query.4)))
                 ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                 (and
                  ;; def=FStar.Algebra.Monoid.fst(173,11-173,47); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                  (or
                   label_4
                   ;; def=FStar.Algebra.Monoid.fst(173,11-173,47); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                   (iff
                    ;; def=FStar.Algebra.Monoid.fst(173,12-173,24); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                    (Valid
                     ;; def=FStar.Algebra.Monoid.fst(173,12-173,24); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                     (FStar.Algebra.Monoid.neg (Prims.l_and @x2 @x3)))
                    ;; def=FStar.Algebra.Monoid.fst(173,30-173,46); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                    (or
                     ;; def=FStar.Algebra.Monoid.fst(173,31-173,36); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                     (Valid
                      ;; def=FStar.Algebra.Monoid.fst(173,31-173,36); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                      (FStar.Algebra.Monoid.neg @x2))
                     ;; def=FStar.Algebra.Monoid.fst(173,40-173,45); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                     (Valid
                      ;; def=FStar.Algebra.Monoid.fst(173,40-173,45); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                      (FStar.Algebra.Monoid.neg @x3)))))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 Prims.unit)
                      ;; def=FStar.Algebra.Monoid.fst(173,11-173,47); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                      (iff
                       ;; def=FStar.Algebra.Monoid.fst(173,12-173,24); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                       (Valid
                        ;; def=FStar.Algebra.Monoid.fst(173,12-173,24); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                        (FStar.Algebra.Monoid.neg (Prims.l_and @x2 @x3)))
                       ;; def=FStar.Algebra.Monoid.fst(173,30-173,46); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                       (or
                        ;; def=FStar.Algebra.Monoid.fst(173,31-173,36); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                        (Valid
                         ;; def=FStar.Algebra.Monoid.fst(173,31-173,36); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                         (FStar.Algebra.Monoid.neg @x2))
                        ;; def=FStar.Algebra.Monoid.fst(173,40-173,45); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                        (Valid
                         ;; def=FStar.Algebra.Monoid.fst(173,40-173,45); use=FStar.Algebra.Monoid.fst(173,4-173,10)
                         (FStar.Algebra.Monoid.neg @x3)))))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(174,12-174,17)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.unit)
                         ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=FStar.Algebra.Monoid.fst(174,12-174,17)
                         (iff
                          ;; def=FStar.PropositionalExtensionality.fst(41,21-41,33); use=FStar.Algebra.Monoid.fst(174,12-174,17)
                          (iff
                           ;; def=FStar.Algebra.Monoid.fst(174,18-174,32); use=FStar.Algebra.Monoid.fst(174,12-174,17)
                           (Valid
                            ;; def=FStar.Algebra.Monoid.fst(174,18-174,32); use=FStar.Algebra.Monoid.fst(174,12-174,17)
                            (FStar.Algebra.Monoid.neg (Prims.l_and @x2 @x3)))
                           ;; def=FStar.Algebra.Monoid.fst(174,33-174,49); use=FStar.Algebra.Monoid.fst(174,12-174,17)
                           (or
                            ;; def=FStar.Algebra.Monoid.fst(174,34-174,39); use=FStar.Algebra.Monoid.fst(174,12-174,17)
                            (Valid
                             ;; def=FStar.Algebra.Monoid.fst(174,34-174,39); use=FStar.Algebra.Monoid.fst(174,12-174,17)
                             (FStar.Algebra.Monoid.neg @x2))
                            ;; def=FStar.Algebra.Monoid.fst(174,43-174,48); use=FStar.Algebra.Monoid.fst(174,12-174,17)
                            (Valid
                             ;; def=FStar.Algebra.Monoid.fst(174,43-174,48); use=FStar.Algebra.Monoid.fst(174,12-174,17)
                             (FStar.Algebra.Monoid.neg @x3))))
                          ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=FStar.Algebra.Monoid.fst(174,12-174,17)
                          (=
                           (FStar.Algebra.Monoid.neg (Prims.l_and @x2 @x3))
                           (Prims.l_or (FStar.Algebra.Monoid.neg @x2) (FStar.Algebra.Monoid.neg @x3)))))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(174,12-174,17)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(174,12-174,17)
                         (ApplyTT @x4 @x6)))
                       :qid @query.6)))
                    :qid @query.5))))
                :qid @query.3)))
             :qid @query.2))
           ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Tm_arrow_0f7b49b37b7cf755d1dea0703e6f919b)
              ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(176,2-176,16)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 Prims.unit)
                  ;; def=FStar.Classical.fsti(233,12-233,43); use=FStar.Algebra.Monoid.fst(176,2-176,16)
                  (forall ((@x4 Term) (@x5 Term))
                   (! (implies
                     (and (HasType @x4 Prims.prop) (HasType @x5 Prims.prop))
                     ;; def=FStar.Algebra.Monoid.fst(172,43-172,77); use=FStar.Algebra.Monoid.fst(176,2-176,16)
                     (=
                      (FStar.Algebra.Monoid.neg (Prims.l_and @x4 @x5))
                      (Prims.l_or (FStar.Algebra.Monoid.neg @x4) (FStar.Algebra.Monoid.neg @x5))))
                    :qid @query.9)))
                 ;; def=FStar.Algebra.Monoid.fst(160,14-160,88); use=FStar.Algebra.Monoid.fst(177,2-177,23)
                 (and
                  ;; def=FStar.Algebra.Monoid.fst(160,15-160,49); use=FStar.Algebra.Monoid.fst(177,2-177,23)
                  (or
                   label_5
                   ;; def=FStar.Algebra.Monoid.fst(160,15-160,49); use=FStar.Algebra.Monoid.fst(177,2-177,23)
                   (Valid
                    ;; def=FStar.Algebra.Monoid.fst(160,15-160,49); use=FStar.Algebra.Monoid.fst(177,2-177,23)
                    (FStar.Algebra.Monoid.monoid_morphism_unit_lemma
                     U_zero
                     U_zero
                     Prims.prop
                     Prims.prop
                     FStar.Algebra.Monoid.neg@tok
                     (FStar.Algebra.Monoid.conjunction_monoid Dummy_value)
                     (FStar.Algebra.Monoid.disjunction_monoid Dummy_value))))
                  ;; def=FStar.Algebra.Monoid.fst(160,53-160,87); use=FStar.Algebra.Monoid.fst(177,2-177,23)
                  (or
                   label_6
                   ;; def=FStar.Algebra.Monoid.fst(160,53-160,87); use=FStar.Algebra.Monoid.fst(177,2-177,23)
                   (Valid
                    ;; def=FStar.Algebra.Monoid.fst(160,53-160,87); use=FStar.Algebra.Monoid.fst(177,2-177,23)
                    (FStar.Algebra.Monoid.monoid_morphism_mult_lemma
                     U_zero
                     U_zero
                     Prims.prop
                     Prims.prop
                     FStar.Algebra.Monoid.neg@tok
                     (FStar.Algebra.Monoid.conjunction_monoid Dummy_value)
                     (FStar.Algebra.Monoid.disjunction_monoid Dummy_value))))))
                :qid @query.8)))
             :qid @query.7))))
         :qid @query.1)))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.Monoid.uu___1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.Monoid.uu___1; Namespace FStar.Algebra.Monoid
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.Algebra.Monoid.neg@tok))
  :named @kick_partial_app_6b27e662a11efbd3928295a48c91c654))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b7a1163cc9682c0f92b80efbce8b2824 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(182,37-182,77); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b7a1163cc9682c0f92b80efbce8b2824 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b7a1163cc9682c0f92b80efbce8b2824 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b7a1163cc9682c0f92b80efbce8b2824))
  :named refinement_kinding_Tm_refine_b7a1163cc9682c0f92b80efbce8b2824))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(182,37-182,77); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b7a1163cc9682c0f92b80efbce8b2824 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Algebra.Monoid.fst(182,43-182,77); use=Prims.fst(422,7-422,10)
           (=
            (FStar.Algebra.Monoid.neg (Prims.l_or @x2 @x3))
            (Prims.l_and (FStar.Algebra.Monoid.neg @x2) (FStar.Algebra.Monoid.neg @x3))))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_b7a1163cc9682c0f92b80efbce8b2824.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b7a1163cc9682c0f92b80efbce8b2824 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b7a1163cc9682c0f92b80efbce8b2824))
  :named refinement_interpretation_Tm_refine_b7a1163cc9682c0f92b80efbce8b2824))
; haseq for Tm_refine_b7a1163cc9682c0f92b80efbce8b2824
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(182,37-182,77); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b7a1163cc9682c0f92b80efbce8b2824 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b7a1163cc9682c0f92b80efbce8b2824 @x0 @x1))))
    :qid haseqTm_refine_b7a1163cc9682c0f92b80efbce8b2824))
  :named haseqTm_refine_b7a1163cc9682c0f92b80efbce8b2824))
; p: prop -> q: prop -> Lemma (ensures neg (p \/ q) == neg p /\ neg q)
(declare-fun Tm_arrow_014be8f38d97b4b3e123e5de06e75353 () Term)
; kinding_Tm_arrow_014be8f38d97b4b3e123e5de06e75353
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_014be8f38d97b4b3e123e5de06e75353 (Tm_type U_zero))
  :named kinding_Tm_arrow_014be8f38d97b4b3e123e5de06e75353))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(182,29-182,77); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_014be8f38d97b4b3e123e5de06e75353)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_014be8f38d97b4b3e123e5de06e75353))
    :qid FStar.Algebra.Monoid_pre_typing_Tm_arrow_014be8f38d97b4b3e123e5de06e75353))
  :named FStar.Algebra.Monoid_pre_typing_Tm_arrow_014be8f38d97b4b3e123e5de06e75353))
; interpretation_Tm_arrow_014be8f38d97b4b3e123e5de06e75353
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.Monoid.fst(182,29-182,77); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_014be8f38d97b4b3e123e5de06e75353)
     (and
      ;; def=FStar.Algebra.Monoid.fst(182,29-182,77); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.prop) (HasType @x2 Prims.prop))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_b7a1163cc9682c0f92b80efbce8b2824 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_014be8f38d97b4b3e123e5de06e75353.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.Monoid.fst(182,29-182,77); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.prop) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_014be8f38d97b4b3e123e5de06e75353.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_014be8f38d97b4b3e123e5de06e75353))
    :qid FStar.Algebra.Monoid_interpretation_Tm_arrow_014be8f38d97b4b3e123e5de06e75353))
  :named FStar.Algebra.Monoid_interpretation_Tm_arrow_014be8f38d97b4b3e123e5de06e75353))


; Encoding query formula : FStar.Algebra.Monoid.neg Prims.l_False /\
; (forall (pure_result: Prims.unit).
;     FStar.Algebra.Monoid.neg Prims.l_False ==>
;     (forall (pure_result: Prims.unit).
;         (FStar.Algebra.Monoid.neg Prims.l_False <==>
;           FStar.Algebra.Monoid.neg Prims.l_False == Prims.l_True) ==>
;         (forall (p: Prims.prop) (q: Prims.prop).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post Prims.unit).
;               (forall (pure_result: Prims.unit).
;                   FStar.Algebra.Monoid.neg (p \/ q) ==
;                   FStar.Algebra.Monoid.neg p /\ FStar.Algebra.Monoid.neg q ==>
;                   p pure_result) ==>
;               (FStar.Algebra.Monoid.neg (p \/ q) <==>
;                 FStar.Algebra.Monoid.neg p /\ FStar.Algebra.Monoid.neg q) /\
;               (forall (pure_result: Prims.unit).
;                   (FStar.Algebra.Monoid.neg (p \/ q) <==>
;                     FStar.Algebra.Monoid.neg p /\ FStar.Algebra.Monoid.neg q) ==>
;                   (forall (pure_result: Prims.unit).
;                       ((FStar.Algebra.Monoid.neg (p \/ q) <==>
;                           FStar.Algebra.Monoid.neg p /\ FStar.Algebra.Monoid.neg q) <==>
;                         FStar.Algebra.Monoid.neg (p \/ q) ==
;                         FStar.Algebra.Monoid.neg p /\ FStar.Algebra.Monoid.neg q) ==>
;                       p pure_result))) /\
;         (forall (any_result:
;             (p: Prims.prop -> q: Prims.prop
;                 -> FStar.Pervasives.Lemma
;                   (ensures
;                     FStar.Algebra.Monoid.neg (p \/ q) ==
;                     FStar.Algebra.Monoid.neg p /\ FStar.Algebra.Monoid.neg q)))
;             (pure_result: Prims.unit).
;             (forall (x: Prims.prop) (y: Prims.prop).
;                 FStar.Algebra.Monoid.neg (x \/ y) ==
;                 FStar.Algebra.Monoid.neg x /\ FStar.Algebra.Monoid.neg y) ==>
;             FStar.Algebra.Monoid.monoid_morphism_unit_lemma FStar.Algebra.Monoid.neg
;               FStar.Algebra.Monoid.disjunction_monoid
;               FStar.Algebra.Monoid.conjunction_monoid /\
;             FStar.Algebra.Monoid.monoid_morphism_mult_lemma FStar.Algebra.Monoid.neg
;               FStar.Algebra.Monoid.disjunction_monoid
;               FStar.Algebra.Monoid.conjunction_monoid)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let uu___2’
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
   ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(180,2-180,8)
   (and
    ;; def=FStar.Algebra.Monoid.fst(180,10-180,19); use=FStar.Algebra.Monoid.fst(180,2-180,8)
    (or
     label_1
     ;; def=FStar.Algebra.Monoid.fst(180,10-180,19); use=FStar.Algebra.Monoid.fst(180,2-180,8)
     (Valid
      ;; def=FStar.Algebra.Monoid.fst(180,10-180,19); use=FStar.Algebra.Monoid.fst(180,2-180,8)
      (FStar.Algebra.Monoid.neg Prims.l_False)))
    ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(180,2-180,8)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.unit)
        ;; def=FStar.Algebra.Monoid.fst(180,10-180,19); use=FStar.Algebra.Monoid.fst(180,2-180,8)
        (Valid
         ;; def=FStar.Algebra.Monoid.fst(180,10-180,19); use=FStar.Algebra.Monoid.fst(180,2-180,8)
         (FStar.Algebra.Monoid.neg Prims.l_False)))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(181,10-181,15)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.unit)
           ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=FStar.Algebra.Monoid.fst(181,10-181,15)
           (iff
            ;; def=FStar.Algebra.Monoid.fst(181,16-181,27); use=FStar.Algebra.Monoid.fst(181,10-181,15)
            (Valid
             ;; def=FStar.Algebra.Monoid.fst(181,16-181,27); use=FStar.Algebra.Monoid.fst(181,10-181,15)
             (FStar.Algebra.Monoid.neg Prims.l_False))
            ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=FStar.Algebra.Monoid.fst(181,10-181,15)
            (= (FStar.Algebra.Monoid.neg Prims.l_False) Prims.l_True)))
          ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
          (and
           (forall ((@x2 Term) (@x3 Term))
            (! (implies
              (and (HasType @x2 Prims.prop) (HasType @x3 Prims.prop))
              ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (Prims.pure_post U_zero Prims.unit))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(183,4-184,49)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (or label_2 (HasType @x5 Prims.unit))
                      ;; def=FStar.Algebra.Monoid.fst(182,43-182,77); use=FStar.Algebra.Monoid.fst(183,4-184,49)
                      (or
                       label_3
                       ;; def=FStar.Algebra.Monoid.fst(182,43-182,77); use=FStar.Algebra.Monoid.fst(183,4-184,49)
                       (=
                        (FStar.Algebra.Monoid.neg (Prims.l_or @x2 @x3))
                        (Prims.l_and (FStar.Algebra.Monoid.neg @x2) (FStar.Algebra.Monoid.neg @x3)))))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(183,4-184,49)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(183,4-184,49)
                      (ApplyTT @x4 @x5)))
                    :pattern
                     (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(183,4-184,49)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(183,4-184,49)
                       (ApplyTT @x4 @x5)))
                    :qid @query.4)))
                 ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                 (and
                  ;; def=FStar.Algebra.Monoid.fst(183,11-183,47); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                  (or
                   label_4
                   ;; def=FStar.Algebra.Monoid.fst(183,11-183,47); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                   (iff
                    ;; def=FStar.Algebra.Monoid.fst(183,12-183,24); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                    (Valid
                     ;; def=FStar.Algebra.Monoid.fst(183,12-183,24); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                     (FStar.Algebra.Monoid.neg (Prims.l_or @x2 @x3)))
                    ;; def=FStar.Algebra.Monoid.fst(183,30-183,46); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                    (and
                     ;; def=FStar.Algebra.Monoid.fst(183,31-183,36); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                     (Valid
                      ;; def=FStar.Algebra.Monoid.fst(183,31-183,36); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                      (FStar.Algebra.Monoid.neg @x2))
                     ;; def=FStar.Algebra.Monoid.fst(183,40-183,45); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                     (Valid
                      ;; def=FStar.Algebra.Monoid.fst(183,40-183,45); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                      (FStar.Algebra.Monoid.neg @x3)))))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 Prims.unit)
                      ;; def=FStar.Algebra.Monoid.fst(183,11-183,47); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                      (iff
                       ;; def=FStar.Algebra.Monoid.fst(183,12-183,24); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                       (Valid
                        ;; def=FStar.Algebra.Monoid.fst(183,12-183,24); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                        (FStar.Algebra.Monoid.neg (Prims.l_or @x2 @x3)))
                       ;; def=FStar.Algebra.Monoid.fst(183,30-183,46); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                       (and
                        ;; def=FStar.Algebra.Monoid.fst(183,31-183,36); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                        (Valid
                         ;; def=FStar.Algebra.Monoid.fst(183,31-183,36); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                         (FStar.Algebra.Monoid.neg @x2))
                        ;; def=FStar.Algebra.Monoid.fst(183,40-183,45); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                        (Valid
                         ;; def=FStar.Algebra.Monoid.fst(183,40-183,45); use=FStar.Algebra.Monoid.fst(183,4-183,10)
                         (FStar.Algebra.Monoid.neg @x3)))))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(184,12-184,17)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.unit)
                         ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=FStar.Algebra.Monoid.fst(184,12-184,17)
                         (iff
                          ;; def=FStar.PropositionalExtensionality.fst(41,21-41,33); use=FStar.Algebra.Monoid.fst(184,12-184,17)
                          (iff
                           ;; def=FStar.Algebra.Monoid.fst(184,18-184,32); use=FStar.Algebra.Monoid.fst(184,12-184,17)
                           (Valid
                            ;; def=FStar.Algebra.Monoid.fst(184,18-184,32); use=FStar.Algebra.Monoid.fst(184,12-184,17)
                            (FStar.Algebra.Monoid.neg (Prims.l_or @x2 @x3)))
                           ;; def=FStar.Algebra.Monoid.fst(184,33-184,49); use=FStar.Algebra.Monoid.fst(184,12-184,17)
                           (and
                            ;; def=FStar.Algebra.Monoid.fst(184,34-184,39); use=FStar.Algebra.Monoid.fst(184,12-184,17)
                            (Valid
                             ;; def=FStar.Algebra.Monoid.fst(184,34-184,39); use=FStar.Algebra.Monoid.fst(184,12-184,17)
                             (FStar.Algebra.Monoid.neg @x2))
                            ;; def=FStar.Algebra.Monoid.fst(184,43-184,48); use=FStar.Algebra.Monoid.fst(184,12-184,17)
                            (Valid
                             ;; def=FStar.Algebra.Monoid.fst(184,43-184,48); use=FStar.Algebra.Monoid.fst(184,12-184,17)
                             (FStar.Algebra.Monoid.neg @x3))))
                          ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=FStar.Algebra.Monoid.fst(184,12-184,17)
                          (=
                           (FStar.Algebra.Monoid.neg (Prims.l_or @x2 @x3))
                           (Prims.l_and
                            (FStar.Algebra.Monoid.neg @x2)
                            (FStar.Algebra.Monoid.neg @x3)))))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(184,12-184,17)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.Monoid.fst(184,12-184,17)
                         (ApplyTT @x4 @x6)))
                       :qid @query.6)))
                    :qid @query.5))))
                :qid @query.3)))
             :qid @query.2))
           ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Tm_arrow_014be8f38d97b4b3e123e5de06e75353)
              ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.Monoid.fst(186,2-186,16)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 Prims.unit)
                  ;; def=FStar.Classical.fsti(233,12-233,43); use=FStar.Algebra.Monoid.fst(186,2-186,16)
                  (forall ((@x4 Term) (@x5 Term))
                   (! (implies
                     (and (HasType @x4 Prims.prop) (HasType @x5 Prims.prop))
                     ;; def=FStar.Algebra.Monoid.fst(182,43-182,77); use=FStar.Algebra.Monoid.fst(186,2-186,16)
                     (=
                      (FStar.Algebra.Monoid.neg (Prims.l_or @x4 @x5))
                      (Prims.l_and (FStar.Algebra.Monoid.neg @x4) (FStar.Algebra.Monoid.neg @x5))))
                    :qid @query.9)))
                 ;; def=FStar.Algebra.Monoid.fst(160,14-160,88); use=FStar.Algebra.Monoid.fst(187,2-187,23)
                 (and
                  ;; def=FStar.Algebra.Monoid.fst(160,15-160,49); use=FStar.Algebra.Monoid.fst(187,2-187,23)
                  (or
                   label_5
                   ;; def=FStar.Algebra.Monoid.fst(160,15-160,49); use=FStar.Algebra.Monoid.fst(187,2-187,23)
                   (Valid
                    ;; def=FStar.Algebra.Monoid.fst(160,15-160,49); use=FStar.Algebra.Monoid.fst(187,2-187,23)
                    (FStar.Algebra.Monoid.monoid_morphism_unit_lemma
                     U_zero
                     U_zero
                     Prims.prop
                     Prims.prop
                     FStar.Algebra.Monoid.neg@tok
                     (FStar.Algebra.Monoid.disjunction_monoid Dummy_value)
                     (FStar.Algebra.Monoid.conjunction_monoid Dummy_value))))
                  ;; def=FStar.Algebra.Monoid.fst(160,53-160,87); use=FStar.Algebra.Monoid.fst(187,2-187,23)
                  (or
                   label_6
                   ;; def=FStar.Algebra.Monoid.fst(160,53-160,87); use=FStar.Algebra.Monoid.fst(187,2-187,23)
                   (Valid
                    ;; def=FStar.Algebra.Monoid.fst(160,53-160,87); use=FStar.Algebra.Monoid.fst(187,2-187,23)
                    (FStar.Algebra.Monoid.monoid_morphism_mult_lemma
                     U_zero
                     U_zero
                     Prims.prop
                     Prims.prop
                     FStar.Algebra.Monoid.neg@tok
                     (FStar.Algebra.Monoid.disjunction_monoid Dummy_value)
                     (FStar.Algebra.Monoid.conjunction_monoid Dummy_value))))))
                :qid @query.8)))
             :qid @query.7))))
         :qid @query.1)))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.Monoid.uu___2, 1)
; STATUS: unsat
