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

(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
; x: a -> Prims.squash (p x)
(declare-fun Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 (Term Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4
;;; Fact-ids: Name FStar.Classical.forall_intro_gtot; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(167,24-167,66); use=FStar.Classical.fsti(167,58-167,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x1 @x2 @u3))
     (and
      ;; def=FStar.Classical.fsti(167,24-167,66); use=FStar.Classical.fsti(167,58-167,66)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (Prims.squash (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Classical_interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x1 @x2 @u3)))
    :qid FStar.Classical_interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
  :named FStar.Classical_interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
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
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; kinding_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4
;;; Fact-ids: Name FStar.Classical.forall_intro_gtot; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(167,24-167,66); use=FStar.Classical.fsti(167,58-167,66)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
  :named kinding_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
(declare-fun uu___48 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_839524df17f415c122f40f00685d3fe6 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(19,17-19,28); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_839524df17f415c122f40f00685d3fe6))
  :named refinement_kinding_Tm_refine_839524df17f415c122f40f00685d3fe6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(19,17-19,28); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_839524df17f415c122f40f00685d3fe6 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Tactics.Logic.Lemmas.fst(19,23-19,28); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
           (Valid
            ;; def=FStar.Tactics.Logic.Lemmas.fst(19,23-19,28); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
            (ApplyTT @x2 @x3)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_839524df17f415c122f40f00685d3fe6.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_839524df17f415c122f40f00685d3fe6 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_839524df17f415c122f40f00685d3fe6))
  :named refinement_interpretation_Tm_refine_839524df17f415c122f40f00685d3fe6))
; haseq for Tm_refine_839524df17f415c122f40f00685d3fe6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(19,17-19,28); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1))))
    :qid haseqTm_refine_839524df17f415c122f40f00685d3fe6))
  :named haseqTm_refine_839524df17f415c122f40f00685d3fe6))
; x: a -> Lemma (ensures p x)
(declare-fun Tm_arrow_a0c9732714047c19b36b2602922778b6 (Term Term Universe) Term)
; kinding_Tm_arrow_a0c9732714047c19b36b2602922778b6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(18,19-19,28); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_a0c9732714047c19b36b2602922778b6))
  :named kinding_Tm_arrow_a0c9732714047c19b36b2602922778b6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(18,19-19,28); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x2 @x3 @u4)))
    :qid FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_a0c9732714047c19b36b2602922778b6))
  :named FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_a0c9732714047c19b36b2602922778b6))
; interpretation_Tm_arrow_a0c9732714047c19b36b2602922778b6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(18,19-19,28); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x1 @x2 @u3))
     (and
      ;; def=FStar.Tactics.Logic.Lemmas.fst(18,19-19,28); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_839524df17f415c122f40f00685d3fe6 @x2 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_a0c9732714047c19b36b2602922778b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x1 @x2 @u3)))
    :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_a0c9732714047c19b36b2602922778b6))
  :named FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_a0c9732714047c19b36b2602922778b6))
; Encoding query formula : forall (a: Type) (p: (_: a -> Prims.prop)) (f: (x: a -> Prims.squash (p x))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (forall (x: a). p x) ==> p pure_result) ==>
;     (forall (x: a).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post Prims.unit).
;           (forall (pure_result: Prims.unit). p x ==> p pure_result) ==>
;           (forall (b: Prims.squash (p x)) (any_result: Prims.squash (p x)). p any_result)) /\
;     (forall (any_result: (x: a -> FStar.Pervasives.Lemma (ensures p x))) (pure_result: Prims.unit).
;         (forall (x: a). p x) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fa_intro_lem’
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
       (HasType @x0 (Tm_type uu___48))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___48))
       (HasType @x2 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 uu___48)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fst(18,76-18,95); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 @x0)
                 ;; def=FStar.Tactics.Logic.Lemmas.fst(18,91-18,94); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
                 (or
                  label_2
                  ;; def=FStar.Tactics.Logic.Lemmas.fst(18,91-18,94); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
                  (Valid
                   ;; def=FStar.Tactics.Logic.Lemmas.fst(18,91-18,94); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
                   (ApplyTT @x1 @x5))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
         (and
          ;; def=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 @x0)
             ;; def=Prims.fst(373,4-373,44); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 (Prims.pure_post U_zero Prims.unit))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(19,31-19,34)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (or label_3 (HasType @x6 Prims.unit))
                     ;; def=FStar.Tactics.Logic.Lemmas.fst(19,23-19,28); use=FStar.Tactics.Logic.Lemmas.fst(19,31-19,34)
                     (or
                      label_4
                      ;; def=FStar.Tactics.Logic.Lemmas.fst(19,23-19,28); use=FStar.Tactics.Logic.Lemmas.fst(19,31-19,34)
                      (Valid
                       ;; def=FStar.Tactics.Logic.Lemmas.fst(19,23-19,28); use=FStar.Tactics.Logic.Lemmas.fst(19,31-19,34)
                       (ApplyTT @x1 @x4))))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(19,31-19,34)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(19,31-19,34)
                     (ApplyTT @x5 @x6)))
                   :pattern
                    (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(19,31-19,34)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(19,31-19,34)
                      (ApplyTT @x5 @x6)))
                   :qid @query.6)))
                ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.Logic.Lemmas.fst(19,31-19,34)
                (forall ((@x6 Term))
                 (! (implies
                   (HasType @x6 (Prims.squash (ApplyTT @x1 @x4)))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.Logic.Lemmas.fst(19,31-19,34)
                   (forall ((@x7 Term))
                    (! (implies
                      (HasType @x7 (Prims.squash (ApplyTT @x1 @x4)))
                      ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.Logic.Lemmas.fst(19,31-19,34)
                      (Valid
                       ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.Logic.Lemmas.fst(19,31-19,34)
                       (ApplyTT @x5 @x7)))
                     :qid @query.8)))
                  :qid @query.7)))
               :qid @query.5)))
            :qid @query.4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.Logic.Lemmas.fst(18,97-20,43)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x0 @x1 uu___48))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(20,12-20,24)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.unit)
                 ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Tactics.Logic.Lemmas.fst(20,12-20,24)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 @x0)
                    ;; def=FStar.Classical.fsti(197,28-197,31); use=FStar.Tactics.Logic.Lemmas.fst(20,12-20,24)
                    (Valid
                     ;; def=FStar.Classical.fsti(197,28-197,31); use=FStar.Tactics.Logic.Lemmas.fst(20,12-20,24)
                     (ApplyTT @x1 @x6)))
                   :qid @query.11)))
                ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(20,12-20,24)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(20,12-20,24)
                 (ApplyTT @x3 @x5)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.fa_intro_lem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.prop) (b: Prims.prop) (sa: Prims.squash a) (sb: Prims.squash b).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). a /\ b ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let split_lem’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Prims.squash @x0))
       (HasType @x3 (Prims.squash @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(22,28-22,30)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fst(22,15-22,16); use=FStar.Tactics.Logic.Lemmas.fst(22,15-22,16)
              (or
               label_2
               ;; def=FStar.Tactics.Logic.Lemmas.fst(22,15-22,16); use=FStar.Tactics.Logic.Lemmas.fst(22,15-22,16)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fst(22,15-22,16); use=FStar.Tactics.Logic.Lemmas.fst(22,15-22,16)
                @x0))
              ;; def=FStar.Tactics.Logic.Lemmas.fst(22,18-22,19); use=FStar.Tactics.Logic.Lemmas.fst(22,18-22,19)
              (or
               label_3
               ;; def=FStar.Tactics.Logic.Lemmas.fst(22,18-22,19); use=FStar.Tactics.Logic.Lemmas.fst(22,18-22,19)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fst(22,18-22,19); use=FStar.Tactics.Logic.Lemmas.fst(22,18-22,19)
                @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(22,28-22,30)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(22,28-22,30)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(22,28-22,30)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(22,28-22,30)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.split_lem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: Prims.squash a -> Prims.squash b
(declare-fun Tm_arrow_52a443f9c5c3ac711219b878d562ee7a (Term Term) Term)
(declare-fun Tm_refine_913239c2cf9dc8a14e1f047e0206138d (Term Term) Term)
; interpretation_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,20-29,24); use=FStar.Classical.fsti(29,48-29,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(29,20-29,24); use=FStar.Classical.fsti(29,48-29,54)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.squash @x1)) (HasType (ApplyTT @x0 @x3) (Prims.squash @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical_interpretation_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x1 @x2)))
    :qid FStar.Classical_interpretation_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a))
  :named FStar.Classical_interpretation_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a))
; haseq for Tm_refine_913239c2cf9dc8a14e1f047e0206138d
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fsti(29,34-29,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1))))
    :qid haseqTm_refine_913239c2cf9dc8a14e1f047e0206138d))
  :named haseqTm_refine_913239c2cf9dc8a14e1f047e0206138d))
; kinding_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,20-29,24); use=FStar.Classical.fsti(29,48-29,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a))
  :named kinding_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fsti(29,34-29,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fsti(29,34-29,43)
      (implies
       ;; def=FStar.Classical.fsti(29,20-29,21); use=FStar.Classical.fsti(29,35-29,36)
       (Valid
        ;; def=FStar.Classical.fsti(29,20-29,21); use=FStar.Classical.fsti(29,35-29,36)
        @x2)
       ;; def=FStar.Classical.fsti(29,23-29,24); use=FStar.Classical.fsti(29,41-29,42)
       (Valid
        ;; def=FStar.Classical.fsti(29,23-29,24); use=FStar.Classical.fsti(29,41-29,42)
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
  :named refinement_interpretation_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
; refinement kinding
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fsti(29,34-29,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
  :named refinement_kinding_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (a: Prims.prop) (b: Prims.prop) (f: (_: Prims.squash a -> Prims.squash b)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (a ==> b) ==> p pure_result) ==>
;     (forall (b: Prims.squash (a ==> b)) (any_result: Prims.squash (a ==> b)). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let imp_intro_lem’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(25,2-25,33)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              (implies
               ;; def=FStar.Tactics.Logic.Lemmas.fst(24,19-24,20); use=FStar.Tactics.Logic.Lemmas.fst(24,19-24,20)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fst(24,19-24,20); use=FStar.Tactics.Logic.Lemmas.fst(24,19-24,20)
                @x0)
               ;; def=FStar.Tactics.Logic.Lemmas.fst(24,22-24,23); use=FStar.Tactics.Logic.Lemmas.fst(24,22-24,23)
               (or
                label_2
                ;; def=FStar.Tactics.Logic.Lemmas.fst(24,22-24,23); use=FStar.Tactics.Logic.Lemmas.fst(24,22-24,23)
                (Valid
                 ;; def=FStar.Tactics.Logic.Lemmas.fst(24,22-24,23); use=FStar.Tactics.Logic.Lemmas.fst(24,22-24,23)
                 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(25,2-25,33)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(25,2-25,33)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(25,2-25,33)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(25,2-25,33)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.Logic.Lemmas.fst(25,2-25,33)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.Logic.Lemmas.fst(25,2-25,33)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1))
               ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.Logic.Lemmas.fst(25,2-25,33)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.Logic.Lemmas.fst(25,2-25,33)
                (ApplyTT @x3 @x5)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.imp_intro_lem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_39824678e6bd7420a9de93968d793b3b (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(27,63-27,97); use=FStar.Tactics.Logic.Lemmas.fst(27,63-27,97)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_39824678e6bd7420a9de93968d793b3b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_39824678e6bd7420a9de93968d793b3b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_39824678e6bd7420a9de93968d793b3b))
  :named refinement_kinding_Tm_refine_39824678e6bd7420a9de93968d793b3b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(27,63-27,97); use=FStar.Tactics.Logic.Lemmas.fst(27,63-27,97)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_39824678e6bd7420a9de93968d793b3b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Tactics.Logic.Lemmas.fst(27,63-27,97)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Logic.Lemmas.fst(27,63-27,68)
       (and
        ;; def=FStar.Tactics.Logic.Lemmas.fst(27,23-27,26); use=FStar.Tactics.Logic.Lemmas.fst(27,79-27,82)
        (Valid
         ;; def=FStar.Tactics.Logic.Lemmas.fst(27,23-27,26); use=FStar.Tactics.Logic.Lemmas.fst(27,79-27,82)
         @x2)
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(27,63-27,68)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 Prims.unit)
            ;; def=FStar.Tactics.Logic.Lemmas.fst(27,28-27,31); use=FStar.Tactics.Logic.Lemmas.fst(27,93-27,96)
            (Valid
             ;; def=FStar.Tactics.Logic.Lemmas.fst(27,28-27,31); use=FStar.Tactics.Logic.Lemmas.fst(27,93-27,96)
             @x3))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(27,63-27,97)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(27,63-27,97)
            (= @x4 @x1)))
          :qid refinement_interpretation_Tm_refine_39824678e6bd7420a9de93968d793b3b.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_39824678e6bd7420a9de93968d793b3b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_39824678e6bd7420a9de93968d793b3b))
  :named refinement_interpretation_Tm_refine_39824678e6bd7420a9de93968d793b3b))
; haseq for Tm_refine_39824678e6bd7420a9de93968d793b3b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(27,63-27,97); use=FStar.Tactics.Logic.Lemmas.fst(27,63-27,97)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_39824678e6bd7420a9de93968d793b3b @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_39824678e6bd7420a9de93968d793b3b @x0 @x1))))
    :qid haseqTm_refine_39824678e6bd7420a9de93968d793b3b))
  :named haseqTm_refine_39824678e6bd7420a9de93968d793b3b))
; _: unit -> Lemma (requires req) (ensures ens)
(declare-fun Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f (Term Term) Term)
; kinding_Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(27,55-27,97); use=FStar.Tactics.Logic.Lemmas.fst(27,55-27,97)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f))
  :named kinding_Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(27,55-27,97); use=FStar.Tactics.Logic.Lemmas.fst(27,55-27,97)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f @x2 @x3)))
    :qid FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f))
  :named FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f))
; interpretation_Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(27,55-27,97); use=FStar.Tactics.Logic.Lemmas.fst(27,55-27,97)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f @x1 @x2))
     (and
      ;; def=FStar.Tactics.Logic.Lemmas.fst(27,55-27,97); use=FStar.Tactics.Logic.Lemmas.fst(27,55-27,97)
      (forall ((@x3 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Logic.Lemmas.fst(27,63-27,68)
          (Valid
           ;; def=FStar.Tactics.Logic.Lemmas.fst(27,23-27,26); use=FStar.Tactics.Logic.Lemmas.fst(27,79-27,82)
           @x1)
          (HasType @x3 Prims.unit))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_39824678e6bd7420a9de93968d793b3b @x1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f @x1 @x2)))
    :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f))
  :named FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f))
; Encoding query formula : forall (req: Prims.prop)
;   (ens: Prims.prop)
;   (_: Prims.squash req)
;   (h: (_: Prims.unit -> FStar.Pervasives.Lemma (requires req) (ensures ens))).
;   (* - Could not prove post-condition *) req
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __lemma_to_squash’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Prims.squash @x0))
       (HasType @x3 (Tm_arrow_56aa7130e3eb85a164363bb5b9afea0f @x0 @x1)))
      ;; def=FStar.Tactics.Logic.Lemmas.fst(27,23-27,26); use=FStar.Tactics.Logic.Lemmas.fst(28,2-28,6)
      (or
       label_1
       ;; def=FStar.Tactics.Logic.Lemmas.fst(27,23-27,26); use=FStar.Tactics.Logic.Lemmas.fst(27,79-27,82)
       (Valid
        ;; def=FStar.Tactics.Logic.Lemmas.fst(27,23-27,26); use=FStar.Tactics.Logic.Lemmas.fst(27,79-27,82)
        @x0)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.__lemma_to_squash, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop)
;   (q: Prims.prop)
;   (sq: Prims.squash p)
;   (f: (_: Prims.squash p -> Prims.squash q)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). q ==> p pure_result) ==>
;     (forall (b: Prims.squash p) (any_result: Prims.squash q) (any_result: Prims.squash q).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let vbind’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Prims.squash @x0))
       (HasType @x3 (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(30,23-30,27)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fst(30,14-30,15); use=FStar.Tactics.Logic.Lemmas.fst(30,14-30,15)
              (or
               label_2
               ;; def=FStar.Tactics.Logic.Lemmas.fst(30,14-30,15); use=FStar.Tactics.Logic.Lemmas.fst(30,14-30,15)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fst(30,14-30,15); use=FStar.Tactics.Logic.Lemmas.fst(30,14-30,15)
                @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(30,23-30,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(30,23-30,27)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(30,23-30,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(30,23-30,27)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.Logic.Lemmas.fst(30,23-30,27)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 (Prims.squash @x0))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.Logic.Lemmas.fst(30,23-30,27)
            (forall ((@x6 Term))
             (! (implies
               (HasType @x6 (Prims.squash @x1))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.Logic.Lemmas.fst(30,23-30,27)
               (forall ((@x7 Term))
                (! (implies
                  (HasType @x7 (Prims.squash @x1))
                  ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.Logic.Lemmas.fst(30,23-30,27)
                  (Valid
                   ;; def=Prims.fst(419,90-419,102); use=FStar.Tactics.Logic.Lemmas.fst(30,23-30,27)
                   (ApplyTT @x4 @x7)))
                 :qid @query.5)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.vbind, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(30,28-30,36); use=FStar.Tactics.Logic.Lemmas.fst(32,4-32,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named refinement_kinding_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(30,28-30,36); use=FStar.Tactics.Logic.Lemmas.fst(32,4-32,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.Logic.Lemmas.fsti(30,28-30,36); use=FStar.Tactics.Logic.Lemmas.fst(32,4-32,10)
      (or
       ;; def=FStar.Tactics.Logic.Lemmas.fst(32,12-32,13); use=FStar.Tactics.Logic.Lemmas.fst(32,12-32,13)
       (Valid
        ;; def=FStar.Tactics.Logic.Lemmas.fst(32,12-32,13); use=FStar.Tactics.Logic.Lemmas.fst(32,12-32,13)
        @x2)
       ;; def=FStar.Tactics.Logic.Lemmas.fst(32,15-32,16); use=FStar.Tactics.Logic.Lemmas.fst(32,15-32,16)
       (Valid
        ;; def=FStar.Tactics.Logic.Lemmas.fst(32,15-32,16); use=FStar.Tactics.Logic.Lemmas.fst(32,15-32,16)
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named refinement_interpretation_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
; haseq for Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(30,28-30,36); use=FStar.Tactics.Logic.Lemmas.fst(32,4-32,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1))))
    :qid haseqTm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named haseqTm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))


; Encoding query formula : forall (p: Prims.prop)
;   (q: Prims.prop)
;   (phi: Prims.prop)
;   (o: Prims.squash (p \/ q))
;   (l: Prims.squash (p ==> phi))
;   (r: Prims.squash (q ==> phi)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). phi ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let or_ind’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 Prims.prop)
       (HasType @x2 Prims.prop)
       (HasType @x3 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1))
       (HasType @x4 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x2))
       (HasType @x5 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(32,30-32,32)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fst(32,18-32,21); use=FStar.Tactics.Logic.Lemmas.fst(32,18-32,21)
              (or
               label_2
               ;; def=FStar.Tactics.Logic.Lemmas.fst(32,18-32,21); use=FStar.Tactics.Logic.Lemmas.fst(32,18-32,21)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fst(32,18-32,21); use=FStar.Tactics.Logic.Lemmas.fst(32,18-32,21)
                @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(32,30-32,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(32,30-32,32)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(32,30-32,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(32,30-32,32)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x7 Term))
          (! (implies
            (HasType @x7 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x6 @x7)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.or_ind, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.bool () Term)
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
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ce68865ee89c16a426a5f72d4d69b452 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(35,49-35,69); use=FStar.Tactics.Logic.Lemmas.fst(34,4-34,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ce68865ee89c16a426a5f72d4d69b452 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ce68865ee89c16a426a5f72d4d69b452 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ce68865ee89c16a426a5f72d4d69b452))
  :named refinement_kinding_Tm_refine_ce68865ee89c16a426a5f72d4d69b452))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(35,49-35,69); use=FStar.Tactics.Logic.Lemmas.fst(34,4-34,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ce68865ee89c16a426a5f72d4d69b452 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.Logic.Lemmas.fsti(35,49-35,69); use=FStar.Tactics.Logic.Lemmas.fst(34,4-34,12)
      (implies
       ;; def=FStar.Tactics.Logic.Lemmas.fsti(35,50-35,59); use=FStar.Tactics.Logic.Lemmas.fst(34,4-34,12)
       (= @x2 (BoxBool true))
       ;; def=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18); use=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18)
       (Valid
        ;; def=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18); use=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18)
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ce68865ee89c16a426a5f72d4d69b452 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ce68865ee89c16a426a5f72d4d69b452))
  :named refinement_interpretation_Tm_refine_ce68865ee89c16a426a5f72d4d69b452))
; haseq for Tm_refine_ce68865ee89c16a426a5f72d4d69b452
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(35,49-35,69); use=FStar.Tactics.Logic.Lemmas.fst(34,4-34,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ce68865ee89c16a426a5f72d4d69b452 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ce68865ee89c16a426a5f72d4d69b452 @x0 @x1))))
    :qid haseqTm_refine_ce68865ee89c16a426a5f72d4d69b452))
  :named haseqTm_refine_ce68865ee89c16a426a5f72d4d69b452))
(declare-fun Tm_refine_f43a14ea418029049992089ed14dc4a2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(36,57-36,77); use=FStar.Tactics.Logic.Lemmas.fst(34,4-34,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f43a14ea418029049992089ed14dc4a2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f43a14ea418029049992089ed14dc4a2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f43a14ea418029049992089ed14dc4a2))
  :named refinement_kinding_Tm_refine_f43a14ea418029049992089ed14dc4a2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(36,57-36,77); use=FStar.Tactics.Logic.Lemmas.fst(34,4-34,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f43a14ea418029049992089ed14dc4a2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.Logic.Lemmas.fsti(36,57-36,77); use=FStar.Tactics.Logic.Lemmas.fst(34,4-34,12)
      (implies
       ;; def=FStar.Tactics.Logic.Lemmas.fsti(36,58-36,68); use=FStar.Tactics.Logic.Lemmas.fst(34,4-34,12)
       (= @x2 (BoxBool false))
       ;; def=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18); use=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18)
       (Valid
        ;; def=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18); use=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18)
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f43a14ea418029049992089ed14dc4a2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f43a14ea418029049992089ed14dc4a2))
  :named refinement_interpretation_Tm_refine_f43a14ea418029049992089ed14dc4a2))
; haseq for Tm_refine_f43a14ea418029049992089ed14dc4a2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(36,57-36,77); use=FStar.Tactics.Logic.Lemmas.fst(34,4-34,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f43a14ea418029049992089ed14dc4a2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f43a14ea418029049992089ed14dc4a2 @x0 @x1))))
    :qid haseqTm_refine_f43a14ea418029049992089ed14dc4a2))
  :named haseqTm_refine_f43a14ea418029049992089ed14dc4a2))
; Encoding query formula : forall (b: Prims.bool)
;   (phi: Prims.prop)
;   (l: Prims.squash (b == true ==> phi))
;   (r: Prims.squash (b == false ==> phi)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). phi ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bool_ind’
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
       (HasType @x0 Prims.bool)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_refine_ce68865ee89c16a426a5f72d4d69b452 @x0 @x1))
       (HasType @x3 (Tm_refine_f43a14ea418029049992089ed14dc4a2 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(34,25-34,27)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18); use=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18)
              (or
               label_2
               ;; def=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18); use=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18); use=FStar.Tactics.Logic.Lemmas.fst(34,15-34,18)
                @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(34,25-34,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(34,25-34,27)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(34,25-34,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(34,25-34,27)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.bool_ind, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.prop) (q: Prims.prop) (_: Prims.squash p).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). p \/ q ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let or_intro_1’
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
      (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop) (HasType @x2 (Prims.squash @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(36,25-36,27)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fsti(39,61-39,69); use=FStar.Tactics.Logic.Lemmas.fst(36,25-36,27)
              (or
               label_2
               ;; def=FStar.Tactics.Logic.Lemmas.fst(36,16-36,17); use=FStar.Tactics.Logic.Lemmas.fst(36,16-36,17)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fst(36,16-36,17); use=FStar.Tactics.Logic.Lemmas.fst(36,16-36,17)
                @x0)
               ;; def=FStar.Tactics.Logic.Lemmas.fst(36,19-36,20); use=FStar.Tactics.Logic.Lemmas.fst(36,19-36,20)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fst(36,19-36,20); use=FStar.Tactics.Logic.Lemmas.fst(36,19-36,20)
                @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(36,25-36,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(36,25-36,27)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(36,25-36,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(36,25-36,27)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x3 @x4)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.or_intro_1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.prop) (q: Prims.prop) (_: Prims.squash q).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). p \/ q ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let or_intro_2’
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
      (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop) (HasType @x2 (Prims.squash @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(38,25-38,27)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fsti(41,61-41,69); use=FStar.Tactics.Logic.Lemmas.fst(38,25-38,27)
              (or
               label_2
               ;; def=FStar.Tactics.Logic.Lemmas.fst(38,16-38,17); use=FStar.Tactics.Logic.Lemmas.fst(38,16-38,17)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fst(38,16-38,17); use=FStar.Tactics.Logic.Lemmas.fst(38,16-38,17)
                @x0)
               ;; def=FStar.Tactics.Logic.Lemmas.fst(38,19-38,20); use=FStar.Tactics.Logic.Lemmas.fst(38,19-38,20)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fst(38,19-38,20); use=FStar.Tactics.Logic.Lemmas.fst(38,19-38,20)
                @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(38,25-38,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(38,25-38,27)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(38,25-38,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(38,25-38,27)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x3 @x4)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.or_intro_2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(44,37-44,45); use=FStar.Tactics.Logic.Lemmas.fst(40,4-40,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b88b26704ce5354755b4f9e280b3a2d9))
  :named refinement_kinding_Tm_refine_b88b26704ce5354755b4f9e280b3a2d9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(44,37-44,45); use=FStar.Tactics.Logic.Lemmas.fst(40,4-40,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.Logic.Lemmas.fst(40,16-40,17); use=FStar.Tactics.Logic.Lemmas.fst(40,16-40,17)
      (Valid
       ;; def=FStar.Tactics.Logic.Lemmas.fst(40,16-40,17); use=FStar.Tactics.Logic.Lemmas.fst(40,16-40,17)
       @x2)
      ;; def=FStar.Tactics.Logic.Lemmas.fst(40,19-40,20); use=FStar.Tactics.Logic.Lemmas.fst(40,19-40,20)
      (Valid
       ;; def=FStar.Tactics.Logic.Lemmas.fst(40,19-40,20); use=FStar.Tactics.Logic.Lemmas.fst(40,19-40,20)
       @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b88b26704ce5354755b4f9e280b3a2d9))
  :named refinement_interpretation_Tm_refine_b88b26704ce5354755b4f9e280b3a2d9))
; haseq for Tm_refine_b88b26704ce5354755b4f9e280b3a2d9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(44,37-44,45); use=FStar.Tactics.Logic.Lemmas.fst(40,4-40,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x0 @x1))))
    :qid haseqTm_refine_b88b26704ce5354755b4f9e280b3a2d9))
  :named haseqTm_refine_b88b26704ce5354755b4f9e280b3a2d9))
(declare-fun Tm_refine_fcbc0459912ef1a927da34909ee1ce81 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(45,37-45,54); use=FStar.Tactics.Logic.Lemmas.fst(40,4-40,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fcbc0459912ef1a927da34909ee1ce81))
  :named refinement_kinding_Tm_refine_fcbc0459912ef1a927da34909ee1ce81))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(45,37-45,54); use=FStar.Tactics.Logic.Lemmas.fst(40,4-40,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.Logic.Lemmas.fsti(45,37-45,54); use=FStar.Tactics.Logic.Lemmas.fst(40,4-40,14)
      (implies
       ;; def=FStar.Tactics.Logic.Lemmas.fsti(45,37-45,54); use=FStar.Tactics.Logic.Lemmas.fst(40,4-40,14)
       (and
        ;; def=FStar.Tactics.Logic.Lemmas.fst(40,16-40,17); use=FStar.Tactics.Logic.Lemmas.fst(40,16-40,17)
        (Valid
         ;; def=FStar.Tactics.Logic.Lemmas.fst(40,16-40,17); use=FStar.Tactics.Logic.Lemmas.fst(40,16-40,17)
         @x2)
        ;; def=FStar.Tactics.Logic.Lemmas.fst(40,19-40,20); use=FStar.Tactics.Logic.Lemmas.fst(40,19-40,20)
        (Valid
         ;; def=FStar.Tactics.Logic.Lemmas.fst(40,19-40,20); use=FStar.Tactics.Logic.Lemmas.fst(40,19-40,20)
         @x3))
       ;; def=FStar.Tactics.Logic.Lemmas.fst(40,22-40,25); use=FStar.Tactics.Logic.Lemmas.fst(40,22-40,25)
       (Valid
        ;; def=FStar.Tactics.Logic.Lemmas.fst(40,22-40,25); use=FStar.Tactics.Logic.Lemmas.fst(40,22-40,25)
        @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_fcbc0459912ef1a927da34909ee1ce81))
  :named refinement_interpretation_Tm_refine_fcbc0459912ef1a927da34909ee1ce81))
; haseq for Tm_refine_fcbc0459912ef1a927da34909ee1ce81
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(45,37-45,54); use=FStar.Tactics.Logic.Lemmas.fst(40,4-40,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x0 @x1 @x2))))
    :qid haseqTm_refine_fcbc0459912ef1a927da34909ee1ce81))
  :named haseqTm_refine_fcbc0459912ef1a927da34909ee1ce81))
; Encoding query formula : forall (p: Prims.prop)
;   (q: Prims.prop)
;   (phi: Prims.prop)
;   (p_and_q: Prims.squash (p /\ q))
;   (f: Prims.squash (p ==> q ==> phi)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). phi ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __and_elim’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 Prims.prop)
       (HasType @x2 Prims.prop)
       (HasType @x3 (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x0 @x1))
       (HasType @x4 (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(40,38-40,40)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fst(40,22-40,25); use=FStar.Tactics.Logic.Lemmas.fst(40,22-40,25)
              (or
               label_2
               ;; def=FStar.Tactics.Logic.Lemmas.fst(40,22-40,25); use=FStar.Tactics.Logic.Lemmas.fst(40,22-40,25)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fst(40,22-40,25); use=FStar.Tactics.Logic.Lemmas.fst(40,22-40,25)
                @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(40,38-40,40)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(40,38-40,40)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(40,38-40,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(40,38-40,40)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.__and_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(49,37-49,45); use=FStar.Tactics.Logic.Lemmas.fst(42,4-42,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b88b26704ce5354755b4f9e280b3a2d9))
  :named refinement_kinding_Tm_refine_b88b26704ce5354755b4f9e280b3a2d9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(49,37-49,45); use=FStar.Tactics.Logic.Lemmas.fst(42,4-42,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.Logic.Lemmas.fst(42,17-42,18); use=FStar.Tactics.Logic.Lemmas.fst(42,17-42,18)
      (Valid
       ;; def=FStar.Tactics.Logic.Lemmas.fst(42,17-42,18); use=FStar.Tactics.Logic.Lemmas.fst(42,17-42,18)
       @x2)
      ;; def=FStar.Tactics.Logic.Lemmas.fst(42,20-42,21); use=FStar.Tactics.Logic.Lemmas.fst(42,20-42,21)
      (Valid
       ;; def=FStar.Tactics.Logic.Lemmas.fst(42,20-42,21); use=FStar.Tactics.Logic.Lemmas.fst(42,20-42,21)
       @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b88b26704ce5354755b4f9e280b3a2d9))
  :named refinement_interpretation_Tm_refine_b88b26704ce5354755b4f9e280b3a2d9))
; haseq for Tm_refine_b88b26704ce5354755b4f9e280b3a2d9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(49,37-49,45); use=FStar.Tactics.Logic.Lemmas.fst(42,4-42,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x0 @x1))))
    :qid haseqTm_refine_b88b26704ce5354755b4f9e280b3a2d9))
  :named haseqTm_refine_b88b26704ce5354755b4f9e280b3a2d9))
(declare-fun Tm_refine_fcbc0459912ef1a927da34909ee1ce81 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(50,37-50,54); use=FStar.Tactics.Logic.Lemmas.fst(42,4-42,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fcbc0459912ef1a927da34909ee1ce81))
  :named refinement_kinding_Tm_refine_fcbc0459912ef1a927da34909ee1ce81))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(50,37-50,54); use=FStar.Tactics.Logic.Lemmas.fst(42,4-42,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.Logic.Lemmas.fsti(50,37-50,54); use=FStar.Tactics.Logic.Lemmas.fst(42,4-42,15)
      (implies
       ;; def=FStar.Tactics.Logic.Lemmas.fsti(50,37-50,54); use=FStar.Tactics.Logic.Lemmas.fst(42,4-42,15)
       (and
        ;; def=FStar.Tactics.Logic.Lemmas.fst(42,17-42,18); use=FStar.Tactics.Logic.Lemmas.fst(42,17-42,18)
        (Valid
         ;; def=FStar.Tactics.Logic.Lemmas.fst(42,17-42,18); use=FStar.Tactics.Logic.Lemmas.fst(42,17-42,18)
         @x2)
        ;; def=FStar.Tactics.Logic.Lemmas.fst(42,20-42,21); use=FStar.Tactics.Logic.Lemmas.fst(42,20-42,21)
        (Valid
         ;; def=FStar.Tactics.Logic.Lemmas.fst(42,20-42,21); use=FStar.Tactics.Logic.Lemmas.fst(42,20-42,21)
         @x3))
       ;; def=FStar.Tactics.Logic.Lemmas.fst(42,23-42,26); use=FStar.Tactics.Logic.Lemmas.fst(42,23-42,26)
       (Valid
        ;; def=FStar.Tactics.Logic.Lemmas.fst(42,23-42,26); use=FStar.Tactics.Logic.Lemmas.fst(42,23-42,26)
        @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_fcbc0459912ef1a927da34909ee1ce81))
  :named refinement_interpretation_Tm_refine_fcbc0459912ef1a927da34909ee1ce81))
; haseq for Tm_refine_fcbc0459912ef1a927da34909ee1ce81
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(50,37-50,54); use=FStar.Tactics.Logic.Lemmas.fst(42,4-42,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x0 @x1 @x2))))
    :qid haseqTm_refine_fcbc0459912ef1a927da34909ee1ce81))
  :named haseqTm_refine_fcbc0459912ef1a927da34909ee1ce81))
; Encoding query formula : forall (p: Prims.prop)
;   (q: Prims.prop)
;   (phi: Prims.prop)
;   (p_and_q: Prims.squash (p /\ q))
;   (f: Prims.squash (p ==> q ==> phi)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). phi ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __and_elim'’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 Prims.prop)
       (HasType @x2 Prims.prop)
       (HasType @x3 (Tm_refine_b88b26704ce5354755b4f9e280b3a2d9 @x0 @x1))
       (HasType @x4 (Tm_refine_fcbc0459912ef1a927da34909ee1ce81 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(42,39-42,41)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fst(42,23-42,26); use=FStar.Tactics.Logic.Lemmas.fst(42,23-42,26)
              (or
               label_2
               ;; def=FStar.Tactics.Logic.Lemmas.fst(42,23-42,26); use=FStar.Tactics.Logic.Lemmas.fst(42,23-42,26)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fst(42,23-42,26); use=FStar.Tactics.Logic.Lemmas.fst(42,23-42,26)
                @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(42,39-42,41)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(42,39-42,41)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(42,39-42,41)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(42,39-42,41)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.__and_elim', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___34 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (x: a) (p: (_: a -> Prims.prop)) (_: Prims.squash (p x)).
;   (* - Could not prove post-condition *) exists (x: a). p x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __witness’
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
       (HasType @x0 (Tm_type uu___34))
       (HasType @x1 @x0)
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___34))
       (HasType @x3 (Prims.squash (ApplyTT @x2 @x1))))
      ;; def=FStar.Tactics.Logic.Lemmas.fsti(53,81-53,100); use=FStar.Tactics.Logic.Lemmas.fst(44,26-44,28)
      (or
       label_1
       ;; def=FStar.Tactics.Logic.Lemmas.fsti(53,81-53,100); use=FStar.Tactics.Logic.Lemmas.fst(44,26-44,28)
       (exists ((@x4 Term))
        (! (and
          (HasType @x4 @x0)
          ;; def=FStar.Tactics.Logic.Lemmas.fsti(53,96-53,99); use=FStar.Tactics.Logic.Lemmas.fst(44,26-44,28)
          (Valid
           ;; def=FStar.Tactics.Logic.Lemmas.fsti(53,96-53,99); use=FStar.Tactics.Logic.Lemmas.fst(44,26-44,28)
           (ApplyTT @x2 @x4)))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.Logic.Lemmas.__witness, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_b46e74b04b958b2e2220a0876a9d032a (Universe Term Term) Term)
; haseq for Tm_refine_1817f777d5994383ef13cd5575240364
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2))))
    :qid haseqTm_refine_1817f777d5994383ef13cd5575240364))
  :named haseqTm_refine_1817f777d5994383ef13cd5575240364))
; haseq for Tm_refine_b46e74b04b958b2e2220a0876a9d032a
;;; Fact-ids: Name FStar.Tactics.Logic.Lemmas.__witness; Namespace FStar.Tactics.Logic.Lemmas
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(53,81-53,100); use=FStar.Tactics.Logic.Lemmas.fst(44,4-44,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2))))
    :qid haseqTm_refine_b46e74b04b958b2e2220a0876a9d032a))
  :named haseqTm_refine_b46e74b04b958b2e2220a0876a9d032a))
; refinement_interpretation
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
      (Valid
       ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
       (ApplyTT @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.Logic.Lemmas.__witness; Namespace FStar.Tactics.Logic.Lemmas
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(53,81-53,100); use=FStar.Tactics.Logic.Lemmas.fst(44,4-44,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.Logic.Lemmas.fsti(53,81-53,100); use=FStar.Tactics.Logic.Lemmas.fst(44,4-44,13)
      (exists ((@x5 Term))
       (! (and
         (HasType @x5 @x3)
         ;; def=FStar.Tactics.Logic.Lemmas.fsti(53,96-53,99); use=FStar.Tactics.Logic.Lemmas.fst(44,4-44,13)
         (Valid
          ;; def=FStar.Tactics.Logic.Lemmas.fsti(53,96-53,99); use=FStar.Tactics.Logic.Lemmas.fst(44,4-44,13)
          (ApplyTT @x4 @x5)))
        :qid refinement_interpretation_Tm_refine_b46e74b04b958b2e2220a0876a9d032a.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
  :named refinement_interpretation_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
; refinement kinding
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.Logic.Lemmas.__witness; Namespace FStar.Tactics.Logic.Lemmas
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(53,81-53,100); use=FStar.Tactics.Logic.Lemmas.fst(44,4-44,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
  :named refinement_kinding_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
(push) ;; push{1
; universe local constant
(declare-fun uu___47 () Universe)
(declare-fun label_1 () Bool)


; x: t -> _: squash (pred x) -> squash goal
(declare-fun Tm_arrow_86217eb94f68733aa08e3117be62d10a (Term Term Term Universe) Term)
; kinding_Tm_arrow_86217eb94f68733aa08e3117be62d10a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(46,20-47,69); use=FStar.Tactics.Logic.Lemmas.fst(47,34-47,69)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_86217eb94f68733aa08e3117be62d10a))
  :named kinding_Tm_arrow_86217eb94f68733aa08e3117be62d10a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(46,20-47,69); use=FStar.Tactics.Logic.Lemmas.fst(47,34-47,69)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x2 @x3 @x4 @u5)))
    :qid FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_86217eb94f68733aa08e3117be62d10a))
  :named FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_86217eb94f68733aa08e3117be62d10a))
; interpretation_Tm_arrow_86217eb94f68733aa08e3117be62d10a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(46,20-47,69); use=FStar.Tactics.Logic.Lemmas.fst(47,34-47,69)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Tactics.Logic.Lemmas.fst(46,20-47,69); use=FStar.Tactics.Logic.Lemmas.fst(47,34-47,69)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 (Prims.squash (ApplyTT @x2 @x5))))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) (Prims.squash @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_86217eb94f68733aa08e3117be62d10a.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.Logic.Lemmas.fst(46,20-47,69); use=FStar.Tactics.Logic.Lemmas.fst(47,34-47,69)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_86217eb94f68733aa08e3117be62d10a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x1 @x2 @x3 @u4)))
    :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_86217eb94f68733aa08e3117be62d10a))
  :named FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_86217eb94f68733aa08e3117be62d10a))


; Encoding query formula : forall (t: Type)
;   (pred: (_: t -> Prims.prop))
;   (goal: Prims.prop)
;   (h: Prims.squash (exists (x: t). pred x))
;   (k: (x: t -> _: Prims.squash (pred x) -> Prims.squash goal)).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.squash (exists (x: t). pred x)) (x: t{pred x}).
;     (* - Could not prove post-condition *) pred x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __elim_exists'’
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
       (HasType @x0 (Tm_type uu___47))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___47))
       (HasType @x2 Prims.prop)
       (HasType @x3 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a uu___47 @x0 @x1))
       (HasType @x4 (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x0 @x1 @x2 uu___47)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.Logic.Lemmas.fst(48,2-48,46)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a uu___47 @x0 @x1))
         ;; def=FStar.Tactics.Logic.Lemmas.fst(48,2-48,46); use=FStar.Tactics.Logic.Lemmas.fst(48,2-48,46)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 (Tm_refine_1817f777d5994383ef13cd5575240364 uu___47 @x1 @x0))
            ;; def=FStar.Tactics.Logic.Lemmas.fst(47,46-47,54); use=FStar.Tactics.Logic.Lemmas.fst(48,44-48,46)
            (or
             label_1
             ;; def=FStar.Tactics.Logic.Lemmas.fst(47,46-47,54); use=FStar.Tactics.Logic.Lemmas.fst(48,44-48,46)
             (Valid
              ;; def=FStar.Tactics.Logic.Lemmas.fst(47,46-47,54); use=FStar.Tactics.Logic.Lemmas.fst(48,44-48,46)
              (ApplyTT @x1 @x6))))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.__elim_exists', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_04bad212fe88db6f09a6fd853ea1a53b (Universe Term Term) Term)
; haseq for Tm_refine_04bad212fe88db6f09a6fd853ea1a53b
;;; Fact-ids: Name FStar.Classical.forall_intro_gtot; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fsti(168,6-168,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u0 @x1 @x2))))
    :qid haseqTm_refine_04bad212fe88db6f09a6fd853ea1a53b))
  :named haseqTm_refine_04bad212fe88db6f09a6fd853ea1a53b))
; refinement_interpretation
;;; Fact-ids: Name FStar.Classical.forall_intro_gtot; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fsti(168,6-168,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fsti(168,6-168,24)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.Classical.fsti(168,21-168,24); use=FStar.Classical.fsti(168,21-168,24)
         (Valid
          ;; def=FStar.Classical.fsti(168,21-168,24); use=FStar.Classical.fsti(168,21-168,24)
          (ApplyTT @x4 @x5)))
        :qid refinement_interpretation_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b))
  :named refinement_interpretation_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b))
; refinement kinding
;;; Fact-ids: Name FStar.Classical.forall_intro_gtot; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fsti(168,6-168,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b))
  :named refinement_kinding_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b))
(push) ;; push{1
; universe local constant
(declare-fun uu___33 () Universe)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (t: Type) (pred: (_: t -> Prims.prop)) (h: Prims.squash (forall (x: t). pred x)) (x: t).
;   (* - Could not prove post-condition *) pred x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __forall_inst’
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
       (HasType @x0 (Tm_type uu___33))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___33))
       (HasType @x2 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b uu___33 @x0 @x1))
       (HasType @x3 @x0))
      ;; def=FStar.Tactics.Logic.Lemmas.fst(50,90-50,98); use=FStar.Tactics.Logic.Lemmas.fst(51,4-51,6)
      (or
       label_1
       ;; def=FStar.Tactics.Logic.Lemmas.fst(50,90-50,98); use=FStar.Tactics.Logic.Lemmas.fst(51,4-51,6)
       (Valid
        ;; def=FStar.Tactics.Logic.Lemmas.fst(50,90-50,98); use=FStar.Tactics.Logic.Lemmas.fst(51,4-51,6)
        (ApplyTT @x1 @x3))))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.__forall_inst, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___33 () Universe)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (t: Type) (pred: (_: t -> Prims.prop)) (h: Prims.squash (forall (x: t). pred x)) (x: t).
;   (* - Could not prove post-condition *) pred x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __forall_inst_sq’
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
       (HasType @x0 (Tm_type uu___33))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___33))
       (HasType @x2 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b uu___33 @x0 @x1))
       (HasType @x3 @x0))
      ;; def=FStar.Tactics.Logic.Lemmas.fst(53,93-53,101); use=FStar.Tactics.Logic.Lemmas.fst(54,4-54,6)
      (or
       label_1
       ;; def=FStar.Tactics.Logic.Lemmas.fst(53,93-53,101); use=FStar.Tactics.Logic.Lemmas.fst(54,4-54,6)
       (Valid
        ;; def=FStar.Tactics.Logic.Lemmas.fst(53,93-53,101); use=FStar.Tactics.Logic.Lemmas.fst(54,4-54,6)
        (ApplyTT @x1 @x3))))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.__forall_inst_sq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___59 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type) (p: (_: a -> Prims.prop)) (v: Prims.squash (exists (x: a). p x)) (phi: Prims.prop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (x: a). p x ==> phi) /\ (forall (pure_result: Prims.unit). phi ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sklem0’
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
       (HasType @x0 (Tm_type uu___59))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___59))
       (HasType @x2 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a uu___59 @x0 @x1))
       (HasType @x3 Prims.prop))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Tactics.Logic.Lemmas.fst(57,18-57,41); use=FStar.Tactics.Logic.Lemmas.fst(58,24-58,26)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 @x0)
              ;; def=FStar.Tactics.Logic.Lemmas.fst(57,29-57,32); use=FStar.Tactics.Logic.Lemmas.fst(58,24-58,26)
              (Valid
               ;; def=FStar.Tactics.Logic.Lemmas.fst(57,29-57,32); use=FStar.Tactics.Logic.Lemmas.fst(58,24-58,26)
               (ApplyTT @x1 @x5)))
             ;; def=FStar.Tactics.Logic.Lemmas.fst(56,73-56,76); use=FStar.Tactics.Logic.Lemmas.fst(57,37-57,40)
             (Valid
              ;; def=FStar.Tactics.Logic.Lemmas.fst(56,73-56,76); use=FStar.Tactics.Logic.Lemmas.fst(57,37-57,40)
              @x3))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(58,24-58,26)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fst(56,73-56,76); use=FStar.Tactics.Logic.Lemmas.fst(58,17-58,20)
              (or
               label_2
               ;; def=FStar.Tactics.Logic.Lemmas.fst(56,73-56,76); use=FStar.Tactics.Logic.Lemmas.fst(58,17-58,20)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fst(56,73-56,76); use=FStar.Tactics.Logic.Lemmas.fst(58,17-58,20)
                @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(58,24-58,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(58,24-58,26)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(58,24-58,26)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(58,24-58,26)
               (ApplyTT @x4 @x5)))
            :qid @query.3)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x4 @x5)))
           :qid @query.4)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.sklem0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___60 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; x: a{b x} -> squash (_ x)
(declare-fun Tm_arrow_760bc73552ced12228475d0678213fa5 (Universe Term Term Term) Term)
; kinding_Tm_arrow_760bc73552ced12228475d0678213fa5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(67,3-67,32); use=FStar.Tactics.Logic.Lemmas.fst(60,4-60,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_760bc73552ced12228475d0678213fa5 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_760bc73552ced12228475d0678213fa5 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_arrow_760bc73552ced12228475d0678213fa5))
  :named kinding_Tm_arrow_760bc73552ced12228475d0678213fa5))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(67,3-67,32); use=FStar.Tactics.Logic.Lemmas.fst(60,4-60,21)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_760bc73552ced12228475d0678213fa5 @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_760bc73552ced12228475d0678213fa5 @u2 @x3 @x4 @x5)))
    :qid FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_760bc73552ced12228475d0678213fa5))
  :named FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_760bc73552ced12228475d0678213fa5))
; interpretation_Tm_arrow_760bc73552ced12228475d0678213fa5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fsti(67,3-67,32); use=FStar.Tactics.Logic.Lemmas.fst(60,4-60,21)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_760bc73552ced12228475d0678213fa5 @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Tactics.Logic.Lemmas.fsti(67,3-67,32); use=FStar.Tactics.Logic.Lemmas.fst(60,4-60,21)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_1817f777d5994383ef13cd5575240364 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x5) (Prims.squash (ApplyTT @x4 @x5))))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_760bc73552ced12228475d0678213fa5.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_760bc73552ced12228475d0678213fa5 @u1 @x2 @x3 @x4)))
    :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_760bc73552ced12228475d0678213fa5))
  :named FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_760bc73552ced12228475d0678213fa5))
; Encoding query formula : forall (a: Type)
;   (b: (_: a -> Prims.prop))
;   (_: (_: a -> Prims.prop))
;   (f: (x: a{b x} -> Prims.squash (_ x)))
;   (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     b x /\ (forall (pure_result: Prims.unit). _ x ==> p pure_result) ==>
;     b x /\
;     (forall (any_result: a).
;         x == any_result ==>
;         (forall (any_result: Prims.squash (_ x)).
;             b x /\ (forall (pure_result: Prims.unit). b x ==> p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_from_squash’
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
       (HasType @x0 (Tm_type uu___60))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___60))
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___60))
       (HasType @x3 (Tm_arrow_760bc73552ced12228475d0678213fa5 uu___60 @x1 @x0 @x2))
       (HasType @x4 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Tactics.Logic.Lemmas.fsti(67,60-67,65); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
          (Valid
           ;; def=FStar.Tactics.Logic.Lemmas.fsti(67,60-67,65); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
           (ApplyTT @x1 @x4))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fsti(67,76-67,82); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
              (or
               label_2
               ;; def=FStar.Tactics.Logic.Lemmas.fsti(67,76-67,82); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
               (Valid
                ;; def=FStar.Tactics.Logic.Lemmas.fsti(67,76-67,82); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
                (ApplyTT @x2 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
         (and
          ;; def=FStar.Tactics.Logic.Lemmas.fsti(67,7-67,12); use=FStar.Tactics.Logic.Lemmas.fst(60,44-60,45)
          (or
           label_3
           ;; def=FStar.Tactics.Logic.Lemmas.fsti(67,7-67,12); use=FStar.Tactics.Logic.Lemmas.fst(60,44-60,45)
           (Valid
            ;; def=FStar.Tactics.Logic.Lemmas.fsti(67,7-67,12); use=FStar.Tactics.Logic.Lemmas.fst(60,44-60,45)
            (ApplyTT @x1 @x4)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 @x0)
              ;; def=FStar.Tactics.Logic.Lemmas.fsti(67,3-67,4); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
              (= @x4 @x6))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.Logic.Lemmas.fst(60,33-60,61)
             (forall ((@x7 Term))
              (! (implies
                (HasType @x7 (Prims.squash (ApplyTT @x2 @x4)))
                ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Logic.Lemmas.fst(60,49-60,55)
                (and
                 ;; def=FStar.Tactics.Logic.Lemmas.fst(60,56-60,61); use=FStar.Tactics.Logic.Lemmas.fst(60,49-60,55)
                 (or
                  label_4
                  ;; def=FStar.Tactics.Logic.Lemmas.fst(60,56-60,61); use=FStar.Tactics.Logic.Lemmas.fst(60,49-60,55)
                  (Valid
                   ;; def=FStar.Tactics.Logic.Lemmas.fst(60,56-60,61); use=FStar.Tactics.Logic.Lemmas.fst(60,49-60,55)
                   (ApplyTT @x1 @x4)))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(60,49-60,55)
                 (forall ((@x8 Term))
                  (! (implies
                    (and
                     (HasType @x8 Prims.unit)
                     ;; def=FStar.Tactics.Logic.Lemmas.fst(60,56-60,61); use=FStar.Tactics.Logic.Lemmas.fst(60,49-60,55)
                     (Valid
                      ;; def=FStar.Tactics.Logic.Lemmas.fst(60,56-60,61); use=FStar.Tactics.Logic.Lemmas.fst(60,49-60,55)
                      (ApplyTT @x1 @x4)))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(60,49-60,55)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(60,49-60,55)
                     (ApplyTT @x5 @x8)))
                   :qid @query.5))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.Logic.Lemmas.lemma_from_squash, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Uninterpreted function symbol for impure function
(declare-fun FStar.Classical.move_requires (Universe Term Term Term Term Term) Term)
(push) ;; push{1
; universe local constant
(declare-fun uu___82 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_7dd46764c570dbbe56fd4347aea2c401 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(63,18-63,57); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7dd46764c570dbbe56fd4347aea2c401))
  :named refinement_kinding_Tm_refine_7dd46764c570dbbe56fd4347aea2c401))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(63,18-63,57); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,57)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,23)
       (and
        ;; def=FStar.Tactics.Logic.Lemmas.fst(63,34-63,39); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,23)
        (Valid
         ;; def=FStar.Tactics.Logic.Lemmas.fst(63,34-63,39); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,23)
         (ApplyTT @x2 @x3))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,23)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.unit)
            ;; def=FStar.Tactics.Logic.Lemmas.fst(63,50-63,56); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,23)
            (Valid
             ;; def=FStar.Tactics.Logic.Lemmas.fst(63,50-63,56); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,23)
             (ApplyTT @x4 @x3)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,57)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,57)
            (= @x5 @x1)))
          :qid refinement_interpretation_Tm_refine_7dd46764c570dbbe56fd4347aea2c401.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7dd46764c570dbbe56fd4347aea2c401))
  :named refinement_interpretation_Tm_refine_7dd46764c570dbbe56fd4347aea2c401))
; haseq for Tm_refine_7dd46764c570dbbe56fd4347aea2c401
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(63,18-63,57); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x0 @x1 @x2))))
    :qid haseqTm_refine_7dd46764c570dbbe56fd4347aea2c401))
  :named haseqTm_refine_7dd46764c570dbbe56fd4347aea2c401))
; x: a -> Lemma (requires pre x) (ensures post x)
(declare-fun Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 (Term Term Term Universe) Term)
; kinding_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(62,13-63,57); use=FStar.Tactics.Logic.Lemmas.fst(63,13-63,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
  :named kinding_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(62,13-63,57); use=FStar.Tactics.Logic.Lemmas.fst(63,13-63,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x2 @x3 @x4 @u5)))
    :qid FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
  :named FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
; interpretation_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(62,13-63,57); use=FStar.Tactics.Logic.Lemmas.fst(63,13-63,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Tactics.Logic.Lemmas.fst(62,13-63,57); use=FStar.Tactics.Logic.Lemmas.fst(63,13-63,57)
      (forall ((@x5 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,23)
          (Valid
           ;; def=FStar.Tactics.Logic.Lemmas.fst(63,34-63,39); use=FStar.Tactics.Logic.Lemmas.fst(63,18-63,23)
           (ApplyTT @x1 @x5))
          (HasType @x5 @x2))
         (HasType (ApplyTT @x0 @x5) (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x1 @x5 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x1 @x2 @x3 @u4)))
    :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
  :named FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
(declare-fun Tm_refine_5141da4ac2fa919900b322bd8001a07b (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(65,13-65,37); use=FStar.Tactics.Logic.Lemmas.fst(65,13-65,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5141da4ac2fa919900b322bd8001a07b @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5141da4ac2fa919900b322bd8001a07b @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5141da4ac2fa919900b322bd8001a07b))
  :named refinement_kinding_Tm_refine_5141da4ac2fa919900b322bd8001a07b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(65,13-65,37); use=FStar.Tactics.Logic.Lemmas.fst(65,13-65,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5141da4ac2fa919900b322bd8001a07b @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Tactics.Logic.Lemmas.fst(65,13-65,37)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Logic.Lemmas.fst(65,13-65,18)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=FStar.Tactics.Logic.Lemmas.fst(65,19-65,37); use=FStar.Tactics.Logic.Lemmas.fst(65,13-65,18)
           (implies
            ;; def=FStar.Tactics.Logic.Lemmas.fst(65,20-65,25); use=FStar.Tactics.Logic.Lemmas.fst(65,13-65,18)
            (Valid
             ;; def=FStar.Tactics.Logic.Lemmas.fst(65,20-65,25); use=FStar.Tactics.Logic.Lemmas.fst(65,13-65,18)
             (ApplyTT @x2 @x3))
            ;; def=FStar.Tactics.Logic.Lemmas.fst(65,30-65,36); use=FStar.Tactics.Logic.Lemmas.fst(65,13-65,18)
            (Valid
             ;; def=FStar.Tactics.Logic.Lemmas.fst(65,30-65,36); use=FStar.Tactics.Logic.Lemmas.fst(65,13-65,18)
             (ApplyTT @x4 @x3))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(65,13-65,37)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(65,13-65,37)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_5141da4ac2fa919900b322bd8001a07b.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5141da4ac2fa919900b322bd8001a07b @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5141da4ac2fa919900b322bd8001a07b))
  :named refinement_interpretation_Tm_refine_5141da4ac2fa919900b322bd8001a07b))
; haseq for Tm_refine_5141da4ac2fa919900b322bd8001a07b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(65,13-65,37); use=FStar.Tactics.Logic.Lemmas.fst(65,13-65,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5141da4ac2fa919900b322bd8001a07b @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5141da4ac2fa919900b322bd8001a07b @x0 @x1 @x2))))
    :qid haseqTm_refine_5141da4ac2fa919900b322bd8001a07b))
  :named haseqTm_refine_5141da4ac2fa919900b322bd8001a07b))
; x: a -> Lemma (ensures pre x ==> post x)
(declare-fun Tm_arrow_46056e425b644d7117c443219fc2c399 (Term Term Term Universe) Term)
; kinding_Tm_arrow_46056e425b644d7117c443219fc2c399
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(62,13-65,37); use=FStar.Tactics.Logic.Lemmas.fst(62,13-65,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_46056e425b644d7117c443219fc2c399 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_46056e425b644d7117c443219fc2c399 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_46056e425b644d7117c443219fc2c399))
  :named kinding_Tm_arrow_46056e425b644d7117c443219fc2c399))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(62,13-65,37); use=FStar.Tactics.Logic.Lemmas.fst(62,13-65,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_46056e425b644d7117c443219fc2c399 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_46056e425b644d7117c443219fc2c399 @x2 @x3 @x4 @u5)))
    :qid FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_46056e425b644d7117c443219fc2c399))
  :named FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_46056e425b644d7117c443219fc2c399))
; interpretation_Tm_arrow_46056e425b644d7117c443219fc2c399
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(62,13-65,37); use=FStar.Tactics.Logic.Lemmas.fst(62,13-65,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_46056e425b644d7117c443219fc2c399 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Tactics.Logic.Lemmas.fst(62,13-65,37); use=FStar.Tactics.Logic.Lemmas.fst(62,13-65,37)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (Tm_refine_5141da4ac2fa919900b322bd8001a07b @x2 @x5 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_46056e425b644d7117c443219fc2c399.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_46056e425b644d7117c443219fc2c399 @x1 @x2 @x3 @u4)))
    :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_46056e425b644d7117c443219fc2c399))
  :named FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_46056e425b644d7117c443219fc2c399))
(declare-fun Tm_abs_11e75b536477ef1a8699e96f26eb1c05 (Term Universe Term Term Term) Term)
; tot_fun_Tm_abs_11e75b536477ef1a8699e96f26eb1c05
;;; Fact-ids: 
(assert (! true :named tot_fun_Tm_abs_11e75b536477ef1a8699e96f26eb1c05))
; interpretation_Tm_abs_11e75b536477ef1a8699e96f26eb1c05
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(66,4-66,33); use=FStar.Tactics.Logic.Lemmas.fst(66,4-66,33)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_11e75b536477ef1a8699e96f26eb1c05 @x1 @u2 @x3 @x4 @x5) @x0)
     (FStar.Classical.move_requires @u2 @x1 @x3 @x4 @x5 @x0))
    :pattern ((ApplyTT (Tm_abs_11e75b536477ef1a8699e96f26eb1c05 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_11e75b536477ef1a8699e96f26eb1c05))
  :named interpretation_Tm_abs_11e75b536477ef1a8699e96f26eb1c05))
; Encoding query formula : forall (a: Type)
;   (pre: (_: a -> Prims.prop))
;   (post: (_: a -> Prims.prop))
;   (lem: (x: a -> FStar.Pervasives.Lemma (requires pre x) (ensures post x))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (forall (x: a). pre x ==> post x) ==> p pure_result) ==>
;     (forall (b: (x: a -> FStar.Pervasives.Lemma (ensures pre x ==> post x))).
;         (fun x ->
;             FStar.Classical.move_requires lem x <: FStar.Pervasives.Lemma (ensures pre x ==> post x)
;         ) ==
;         b ==>
;         (forall (pure_result: Prims.unit). (forall (x: a). pre x ==> post x) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lem1_fa’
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
       (HasType @x0 (Tm_type uu___82))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___82))
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___82))
       (HasType @x3 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x1 @x0 @x2 uu___82)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(64,42-68,27)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fst(64,8-64,40); use=FStar.Tactics.Logic.Lemmas.fst(64,42-68,27)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 @x0)
                  ;; def=FStar.Tactics.Logic.Lemmas.fst(64,23-64,28); use=FStar.Tactics.Logic.Lemmas.fst(64,42-68,27)
                  (Valid
                   ;; def=FStar.Tactics.Logic.Lemmas.fst(64,23-64,28); use=FStar.Tactics.Logic.Lemmas.fst(64,42-68,27)
                   (ApplyTT @x1 @x6)))
                 ;; def=FStar.Tactics.Logic.Lemmas.fst(64,33-64,39); use=FStar.Tactics.Logic.Lemmas.fst(64,42-68,27)
                 (or
                  label_2
                  ;; def=FStar.Tactics.Logic.Lemmas.fst(64,33-64,39); use=FStar.Tactics.Logic.Lemmas.fst(64,42-68,27)
                  (Valid
                   ;; def=FStar.Tactics.Logic.Lemmas.fst(64,33-64,39); use=FStar.Tactics.Logic.Lemmas.fst(64,42-68,27)
                   (ApplyTT @x2 @x6))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(64,42-68,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(64,42-68,27)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(64,42-68,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(64,42-68,27)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.Logic.Lemmas.fst(64,42-68,27)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Tm_arrow_46056e425b644d7117c443219fc2c399 @x0 @x1 @x2 uu___82))
             ;; def=FStar.Tactics.Logic.Lemmas.fst(65,6-66,33); use=FStar.Tactics.Logic.Lemmas.fst(65,6-66,33)
             (= (Tm_abs_11e75b536477ef1a8699e96f26eb1c05 @x0 uu___82 @x1 @x2 @x3) @x5))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(68,12-68,24)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 Prims.unit)
                ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Tactics.Logic.Lemmas.fst(68,12-68,24)
                (forall ((@x7 Term))
                 (! (implies
                   (and
                    (HasType @x7 @x0)
                    ;; def=FStar.Tactics.Logic.Lemmas.fst(65,20-65,25); use=FStar.Tactics.Logic.Lemmas.fst(68,12-68,24)
                    (Valid
                     ;; def=FStar.Tactics.Logic.Lemmas.fst(65,20-65,25); use=FStar.Tactics.Logic.Lemmas.fst(68,12-68,24)
                     (ApplyTT @x1 @x7)))
                   ;; def=FStar.Tactics.Logic.Lemmas.fst(65,30-65,36); use=FStar.Tactics.Logic.Lemmas.fst(68,12-68,24)
                   (Valid
                    ;; def=FStar.Tactics.Logic.Lemmas.fst(65,30-65,36); use=FStar.Tactics.Logic.Lemmas.fst(68,12-68,24)
                    (ApplyTT @x2 @x7)))
                  :qid @query.6)))
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(68,12-68,24)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(68,12-68,24)
                (ApplyTT @x4 @x6)))
              :qid @query.5)))
           :qid @query.4)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.lem1_fa, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; a: a -> h1: heap -> Prims.prop
(declare-fun Tm_arrow_31fe7d03224bee7fcd204111b66673d1 (Term Term Universe Universe) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___116 () Universe)
; universe local constant
(declare-fun uu___117 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_25344831c4f09a7fb17827edf704377a (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(71,25-71,68); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_25344831c4f09a7fb17827edf704377a @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_25344831c4f09a7fb17827edf704377a @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_25344831c4f09a7fb17827edf704377a))
  :named refinement_kinding_Tm_refine_25344831c4f09a7fb17827edf704377a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(71,25-71,68); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_25344831c4f09a7fb17827edf704377a @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,68)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,30)
       (and
        ;; def=FStar.Tactics.Logic.Lemmas.fst(71,41-71,48); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,30)
        (Valid
         ;; def=FStar.Tactics.Logic.Lemmas.fst(71,41-71,48); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,30)
         (ApplyTT (ApplyTT @x2 @x3) @x4))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,30)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.unit)
            ;; def=FStar.Tactics.Logic.Lemmas.fst(71,59-71,67); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,30)
            (Valid
             ;; def=FStar.Tactics.Logic.Lemmas.fst(71,59-71,67); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,30)
             (ApplyTT (ApplyTT @x5 @x3) @x4)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,68)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,68)
            (= @x6 @x1)))
          :qid refinement_interpretation_Tm_refine_25344831c4f09a7fb17827edf704377a.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_25344831c4f09a7fb17827edf704377a @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_25344831c4f09a7fb17827edf704377a))
  :named refinement_interpretation_Tm_refine_25344831c4f09a7fb17827edf704377a))
; haseq for Tm_refine_25344831c4f09a7fb17827edf704377a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(71,25-71,68); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_25344831c4f09a7fb17827edf704377a @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_25344831c4f09a7fb17827edf704377a @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_25344831c4f09a7fb17827edf704377a))
  :named haseqTm_refine_25344831c4f09a7fb17827edf704377a))
; x: a -> y: b -> Lemma (requires pre x y) (ensures post x y)
(declare-fun Tm_arrow_579e4d9470a7913247754c796ee6f423 (Term Term Term Term Universe Universe) Term)
; kinding_Tm_arrow_579e4d9470a7913247754c796ee6f423
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(70,13-71,68); use=FStar.Tactics.Logic.Lemmas.fst(71,13-71,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (Tm_arrow_579e4d9470a7913247754c796ee6f423 @x0 @x1 @x2 @x3 @u4 @u5)
     (Tm_type (U_max @u4 @u5)))
    :pattern
     ((HasType
       (Tm_arrow_579e4d9470a7913247754c796ee6f423 @x0 @x1 @x2 @x3 @u4 @u5)
       (Tm_type (U_max @u4 @u5))))
    :qid kinding_Tm_arrow_579e4d9470a7913247754c796ee6f423))
  :named kinding_Tm_arrow_579e4d9470a7913247754c796ee6f423))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(70,13-71,68); use=FStar.Tactics.Logic.Lemmas.fst(71,13-71,68)
  (forall
    ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@u6 Universe) (@u7 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_579e4d9470a7913247754c796ee6f423 @x2 @x3 @x4 @x5 @u6 @u7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_579e4d9470a7913247754c796ee6f423 @x2 @x3 @x4 @x5 @u6 @u7)))
    :qid FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_579e4d9470a7913247754c796ee6f423))
  :named FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_579e4d9470a7913247754c796ee6f423))
; interpretation_Tm_arrow_579e4d9470a7913247754c796ee6f423
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(70,13-71,68); use=FStar.Tactics.Logic.Lemmas.fst(71,13-71,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_579e4d9470a7913247754c796ee6f423 @x1 @x2 @x3 @x4 @u5 @u6))
     (and
      ;; def=FStar.Tactics.Logic.Lemmas.fst(70,13-71,68); use=FStar.Tactics.Logic.Lemmas.fst(71,13-71,68)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,30)
          (Valid
           ;; def=FStar.Tactics.Logic.Lemmas.fst(71,41-71,48); use=FStar.Tactics.Logic.Lemmas.fst(71,25-71,30)
           (ApplyTT (ApplyTT @x1 @x7) @x8))
          (HasType @x7 @x2)
          (HasType @x8 @x3))
         (HasType
          (ApplyTT (ApplyTT @x0 @x7) @x8)
          (Tm_refine_25344831c4f09a7fb17827edf704377a @x1 @x7 @x8 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_579e4d9470a7913247754c796ee6f423.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.Logic.Lemmas.fst(70,13-71,68); use=FStar.Tactics.Logic.Lemmas.fst(71,13-71,68)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 @x2) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_579e4d9470a7913247754c796ee6f423.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_579e4d9470a7913247754c796ee6f423 @x1 @x2 @x3 @x4 @u5 @u6)))
    :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_579e4d9470a7913247754c796ee6f423))
  :named FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_579e4d9470a7913247754c796ee6f423))
(declare-fun Tm_refine_0748009ded711d82daf7d6defc9dbf46 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(73,15-73,43); use=FStar.Tactics.Logic.Lemmas.fst(73,15-73,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0748009ded711d82daf7d6defc9dbf46 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0748009ded711d82daf7d6defc9dbf46 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0748009ded711d82daf7d6defc9dbf46))
  :named refinement_kinding_Tm_refine_0748009ded711d82daf7d6defc9dbf46))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(73,15-73,43); use=FStar.Tactics.Logic.Lemmas.fst(73,15-73,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0748009ded711d82daf7d6defc9dbf46 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Tactics.Logic.Lemmas.fst(73,15-73,43)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Logic.Lemmas.fst(73,15-73,20)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.Tactics.Logic.Lemmas.fst(73,21-73,43); use=FStar.Tactics.Logic.Lemmas.fst(73,15-73,20)
           (implies
            ;; def=FStar.Tactics.Logic.Lemmas.fst(73,22-73,29); use=FStar.Tactics.Logic.Lemmas.fst(73,15-73,20)
            (Valid
             ;; def=FStar.Tactics.Logic.Lemmas.fst(73,22-73,29); use=FStar.Tactics.Logic.Lemmas.fst(73,15-73,20)
             (ApplyTT (ApplyTT @x2 @x3) @x4))
            ;; def=FStar.Tactics.Logic.Lemmas.fst(73,34-73,42); use=FStar.Tactics.Logic.Lemmas.fst(73,15-73,20)
            (Valid
             ;; def=FStar.Tactics.Logic.Lemmas.fst(73,34-73,42); use=FStar.Tactics.Logic.Lemmas.fst(73,15-73,20)
             (ApplyTT (ApplyTT @x5 @x3) @x4))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(73,15-73,43)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(73,15-73,43)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_0748009ded711d82daf7d6defc9dbf46.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0748009ded711d82daf7d6defc9dbf46 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0748009ded711d82daf7d6defc9dbf46))
  :named refinement_interpretation_Tm_refine_0748009ded711d82daf7d6defc9dbf46))
; haseq for Tm_refine_0748009ded711d82daf7d6defc9dbf46
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(73,15-73,43); use=FStar.Tactics.Logic.Lemmas.fst(73,15-73,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0748009ded711d82daf7d6defc9dbf46 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0748009ded711d82daf7d6defc9dbf46 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0748009ded711d82daf7d6defc9dbf46))
  :named haseqTm_refine_0748009ded711d82daf7d6defc9dbf46))
; x: a -> y: b -> Lemma (ensures pre x y ==> post x y)
(declare-fun Tm_arrow_a7c1780a907a243a87f199ab3350cf4d (Term Term Term Term Universe Universe) Term)
; kinding_Tm_arrow_a7c1780a907a243a87f199ab3350cf4d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(70,13-73,43); use=FStar.Tactics.Logic.Lemmas.fst(70,13-73,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (Tm_arrow_a7c1780a907a243a87f199ab3350cf4d @x0 @x1 @x2 @x3 @u4 @u5)
     (Tm_type (U_max @u4 @u5)))
    :pattern
     ((HasType
       (Tm_arrow_a7c1780a907a243a87f199ab3350cf4d @x0 @x1 @x2 @x3 @u4 @u5)
       (Tm_type (U_max @u4 @u5))))
    :qid kinding_Tm_arrow_a7c1780a907a243a87f199ab3350cf4d))
  :named kinding_Tm_arrow_a7c1780a907a243a87f199ab3350cf4d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(70,13-73,43); use=FStar.Tactics.Logic.Lemmas.fst(70,13-73,43)
  (forall
    ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@u6 Universe) (@u7 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a7c1780a907a243a87f199ab3350cf4d @x2 @x3 @x4 @x5 @u6 @u7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_a7c1780a907a243a87f199ab3350cf4d @x2 @x3 @x4 @x5 @u6 @u7)))
    :qid FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_a7c1780a907a243a87f199ab3350cf4d))
  :named FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_a7c1780a907a243a87f199ab3350cf4d))
; interpretation_Tm_arrow_a7c1780a907a243a87f199ab3350cf4d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(70,13-73,43); use=FStar.Tactics.Logic.Lemmas.fst(70,13-73,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a7c1780a907a243a87f199ab3350cf4d @x1 @x2 @x3 @x4 @u5 @u6))
     (and
      ;; def=FStar.Tactics.Logic.Lemmas.fst(70,13-73,43); use=FStar.Tactics.Logic.Lemmas.fst(70,13-73,43)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 @x2))
         (HasType
          (ApplyTT (ApplyTT @x0 @x7) @x8)
          (Tm_refine_0748009ded711d82daf7d6defc9dbf46 @x3 @x7 @x8 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_a7c1780a907a243a87f199ab3350cf4d.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.Logic.Lemmas.fst(70,13-73,43); use=FStar.Tactics.Logic.Lemmas.fst(70,13-73,43)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 @x1) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_a7c1780a907a243a87f199ab3350cf4d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a7c1780a907a243a87f199ab3350cf4d @x1 @x2 @x3 @x4 @u5 @u6)))
    :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_a7c1780a907a243a87f199ab3350cf4d))
  :named FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_a7c1780a907a243a87f199ab3350cf4d))
(declare-fun Tm_abs_1298f950a3c6e4abbc11aa571d5a57a1 (Term Term Universe Term Term Term) Term)
; tot_fun_Tm_abs_1298f950a3c6e4abbc11aa571d5a57a1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(74,4-74,37); use=FStar.Tactics.Logic.Lemmas.fst(74,4-74,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (IsTotFun (Tm_abs_1298f950a3c6e4abbc11aa571d5a57a1 @x0 @x1 @u2 @x3 @x4 @x5))
    :pattern ((Tm_abs_1298f950a3c6e4abbc11aa571d5a57a1 @x0 @x1 @u2 @x3 @x4 @x5))
    :qid tot_fun_Tm_abs_1298f950a3c6e4abbc11aa571d5a57a1))
  :named tot_fun_Tm_abs_1298f950a3c6e4abbc11aa571d5a57a1))
; interpretation_Tm_abs_1298f950a3c6e4abbc11aa571d5a57a1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(74,4-74,37); use=FStar.Tactics.Logic.Lemmas.fst(74,4-74,37)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_1298f950a3c6e4abbc11aa571d5a57a1 @x2 @x3 @u4 @x5 @x6 @x7) @x0) @x1)
     (FStar.Classical.move_requires
      @u4
      @x3
      (ApplyTT @x5 @x0)
      (ApplyTT @x6 @x0)
      (ApplyTT @x7 @x0)
      @x1))
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_1298f950a3c6e4abbc11aa571d5a57a1 @x2 @x3 @u4 @x5 @x6 @x7) @x0) @x1))
    :qid interpretation_Tm_abs_1298f950a3c6e4abbc11aa571d5a57a1))
  :named interpretation_Tm_abs_1298f950a3c6e4abbc11aa571d5a57a1))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (pre: (_: a -> _: b -> Prims.prop))
;   (post: (_: a -> _: b -> Prims.prop))
;   (lem: (x: a -> y: b -> FStar.Pervasives.Lemma (requires pre x y) (ensures post x y))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (x: a) (y: b). pre x y ==> post x y) ==> p pure_result) ==>
;     (forall (b: (x: a -> y: b -> FStar.Pervasives.Lemma (ensures pre x y ==> post x y))).
;         (fun x y ->
;             FStar.Classical.move_requires (lem x) y
;             <:
;             FStar.Pervasives.Lemma (ensures pre x y ==> post x y)) ==
;         b ==>
;         (forall (pure_result: Prims.unit).
;             (forall (x: a) (y: b). pre x y ==> post x y) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lem2_fa’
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
       (HasType @x0 (Tm_type uu___116))
       (HasType @x1 (Tm_type uu___117))
       (HasType @x2 (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x0 @x1 uu___116 uu___117))
       (HasType @x3 (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x0 @x1 uu___116 uu___117))
       (HasType @x4 (Tm_arrow_579e4d9470a7913247754c796ee6f423 @x2 @x0 @x1 @x3 uu___116 uu___117)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(72,52-76,29)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fst(72,8-72,50); use=FStar.Tactics.Logic.Lemmas.fst(72,52-76,29)
              (forall ((@x7 Term) (@x8 Term))
               (! (implies
                 (and
                  (HasType @x7 @x0)
                  (HasType @x8 @x1)
                  ;; def=FStar.Tactics.Logic.Lemmas.fst(72,29-72,36); use=FStar.Tactics.Logic.Lemmas.fst(72,52-76,29)
                  (Valid
                   ;; def=FStar.Tactics.Logic.Lemmas.fst(72,29-72,36); use=FStar.Tactics.Logic.Lemmas.fst(72,52-76,29)
                   (ApplyTT (ApplyTT @x2 @x7) @x8)))
                 ;; def=FStar.Tactics.Logic.Lemmas.fst(72,41-72,49); use=FStar.Tactics.Logic.Lemmas.fst(72,52-76,29)
                 (or
                  label_2
                  ;; def=FStar.Tactics.Logic.Lemmas.fst(72,41-72,49); use=FStar.Tactics.Logic.Lemmas.fst(72,52-76,29)
                  (Valid
                   ;; def=FStar.Tactics.Logic.Lemmas.fst(72,41-72,49); use=FStar.Tactics.Logic.Lemmas.fst(72,52-76,29)
                   (ApplyTT (ApplyTT @x3 @x7) @x8))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(72,52-76,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(72,52-76,29)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(72,52-76,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(72,52-76,29)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.Logic.Lemmas.fst(72,52-76,29)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType
              @x6
              (Tm_arrow_a7c1780a907a243a87f199ab3350cf4d @x0 @x1 @x2 @x3 uu___116 uu___117))
             ;; def=FStar.Tactics.Logic.Lemmas.fst(73,6-74,37); use=FStar.Tactics.Logic.Lemmas.fst(73,6-74,37)
             (= (Tm_abs_1298f950a3c6e4abbc11aa571d5a57a1 @x0 @x1 uu___117 @x2 @x3 @x4) @x6))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(76,12-76,26)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Prims.unit)
                ;; def=FStar.Classical.fsti(233,12-233,43); use=FStar.Tactics.Logic.Lemmas.fst(76,12-76,26)
                (forall ((@x8 Term) (@x9 Term))
                 (! (implies
                   (and
                    (HasType @x8 @x0)
                    (HasType @x9 @x1)
                    ;; def=FStar.Tactics.Logic.Lemmas.fst(73,22-73,29); use=FStar.Tactics.Logic.Lemmas.fst(76,12-76,26)
                    (Valid
                     ;; def=FStar.Tactics.Logic.Lemmas.fst(73,22-73,29); use=FStar.Tactics.Logic.Lemmas.fst(76,12-76,26)
                     (ApplyTT (ApplyTT @x2 @x8) @x9)))
                   ;; def=FStar.Tactics.Logic.Lemmas.fst(73,34-73,42); use=FStar.Tactics.Logic.Lemmas.fst(76,12-76,26)
                   (Valid
                    ;; def=FStar.Tactics.Logic.Lemmas.fst(73,34-73,42); use=FStar.Tactics.Logic.Lemmas.fst(76,12-76,26)
                    (ApplyTT (ApplyTT @x3 @x8) @x9)))
                  :qid @query.6)))
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(76,12-76,26)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(76,12-76,26)
                (ApplyTT @x5 @x7)))
              :qid @query.5)))
           :qid @query.4)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.lem2_fa, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___150 () Universe)
; universe local constant
(declare-fun uu___151 () Universe)
; universe local constant
(declare-fun uu___152 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: a -> _: b -> _: c -> prop
(declare-fun
 Tm_arrow_b6c991d3ee17361bc8034a03e3905028
 (Term Term Term Universe Universe Universe)
 Term)
; kinding_Tm_arrow_b6c991d3ee17361bc8034a03e3905028
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-78,20); use=FStar.Tactics.Logic.Lemmas.fst(78,4-78,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (Tm_arrow_b6c991d3ee17361bc8034a03e3905028 @x0 @x1 @x2 @u3 @u4 @u5)
     (Tm_type (U_max (U_max @u3 @u5) @u4)))
    :pattern
     ((HasType
       (Tm_arrow_b6c991d3ee17361bc8034a03e3905028 @x0 @x1 @x2 @u3 @u4 @u5)
       (Tm_type (U_max (U_max @u3 @u5) @u4))))
    :qid kinding_Tm_arrow_b6c991d3ee17361bc8034a03e3905028))
  :named kinding_Tm_arrow_b6c991d3ee17361bc8034a03e3905028))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-78,20); use=FStar.Tactics.Logic.Lemmas.fst(78,4-78,20)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b6c991d3ee17361bc8034a03e3905028 @x2 @x3 @x4 @u5 @u6 @u7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b6c991d3ee17361bc8034a03e3905028 @x2 @x3 @x4 @u5 @u6 @u7)))
    :qid FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_b6c991d3ee17361bc8034a03e3905028))
  :named FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_b6c991d3ee17361bc8034a03e3905028))
; interpretation_Tm_arrow_b6c991d3ee17361bc8034a03e3905028
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-78,20); use=FStar.Tactics.Logic.Lemmas.fst(78,4-78,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b6c991d3ee17361bc8034a03e3905028 @x1 @x2 @x3 @u4 @u5 @u6))
     (and
      ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-78,20); use=FStar.Tactics.Logic.Lemmas.fst(78,4-78,20)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 @x2) (HasType @x9 @x3))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_b6c991d3ee17361bc8034a03e3905028.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-78,20); use=FStar.Tactics.Logic.Lemmas.fst(78,4-78,20)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 @x1) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_b6c991d3ee17361bc8034a03e3905028.2))
      ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-78,20); use=FStar.Tactics.Logic.Lemmas.fst(78,4-78,20)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_b6c991d3ee17361bc8034a03e3905028.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b6c991d3ee17361bc8034a03e3905028 @x1 @x2 @x3 @u4 @u5 @u6)))
    :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_b6c991d3ee17361bc8034a03e3905028))
  :named FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_b6c991d3ee17361bc8034a03e3905028))

(declare-fun Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(79,32-79,79); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,79)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc))
  :named refinement_kinding_Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(79,32-79,79); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,79)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,79)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,37)
       (and
        ;; def=FStar.Tactics.Logic.Lemmas.fst(79,48-79,57); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,37)
        (Valid
         ;; def=FStar.Tactics.Logic.Lemmas.fst(79,48-79,57); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,37)
         (ApplyTT (ApplyTT (ApplyTT @x2 @x3) @x4) @x5))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,37)
        (forall ((@x7 Term))
         (! (implies
           (and
            (HasType @x7 Prims.unit)
            ;; def=FStar.Tactics.Logic.Lemmas.fst(79,68-79,78); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,37)
            (Valid
             ;; def=FStar.Tactics.Logic.Lemmas.fst(79,68-79,78); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,37)
             (ApplyTT (ApplyTT (ApplyTT @x6 @x3) @x4) @x5)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,79)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,79)
            (= @x7 @x1)))
          :qid refinement_interpretation_Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc.1))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc))
  :named refinement_interpretation_Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc))
; haseq for Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(79,32-79,79); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,79)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_c48a08bf926966e1a04e9b4ebf377ddc))
  :named haseqTm_refine_c48a08bf926966e1a04e9b4ebf377ddc))
; x: a -> y: b -> z: c -> Lemma (requires pre x y z) (ensures post x y z)
(declare-fun
 Tm_arrow_3934ad07a0983c072bcca2d1a371fee3
 (Term Term Term Term Term Universe Universe Universe)
 Term)
; kinding_Tm_arrow_3934ad07a0983c072bcca2d1a371fee3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-79,79); use=FStar.Tactics.Logic.Lemmas.fst(79,13-79,79)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (HasType
     (Tm_arrow_3934ad07a0983c072bcca2d1a371fee3 @x0 @x1 @x2 @x3 @x4 @u5 @u6 @u7)
     (Tm_type (U_max (U_max @u5 @u7) @u6)))
    :pattern
     ((HasType
       (Tm_arrow_3934ad07a0983c072bcca2d1a371fee3 @x0 @x1 @x2 @x3 @x4 @u5 @u6 @u7)
       (Tm_type (U_max (U_max @u5 @u7) @u6))))
    :qid kinding_Tm_arrow_3934ad07a0983c072bcca2d1a371fee3))
  :named kinding_Tm_arrow_3934ad07a0983c072bcca2d1a371fee3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-79,79); use=FStar.Tactics.Logic.Lemmas.fst(79,13-79,79)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe)
     (@u8 Universe)
     (@u9 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_3934ad07a0983c072bcca2d1a371fee3 @x2 @x3 @x4 @x5 @x6 @u7 @u8 @u9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_3934ad07a0983c072bcca2d1a371fee3 @x2 @x3 @x4 @x5 @x6 @u7 @u8 @u9)))
    :qid FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_3934ad07a0983c072bcca2d1a371fee3))
  :named FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_3934ad07a0983c072bcca2d1a371fee3))
; interpretation_Tm_arrow_3934ad07a0983c072bcca2d1a371fee3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-79,79); use=FStar.Tactics.Logic.Lemmas.fst(79,13-79,79)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3934ad07a0983c072bcca2d1a371fee3 @x1 @x2 @x3 @x4 @x5 @u6 @u7 @u8))
     (and
      ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-79,79); use=FStar.Tactics.Logic.Lemmas.fst(79,13-79,79)
      (forall ((@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,37)
          (Valid
           ;; def=FStar.Tactics.Logic.Lemmas.fst(79,48-79,57); use=FStar.Tactics.Logic.Lemmas.fst(79,32-79,37)
           (ApplyTT (ApplyTT (ApplyTT @x1 @x9) @x10) @x11))
          (HasType @x9 @x2)
          (HasType @x10 @x3)
          (HasType @x11 @x4))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11)
          (Tm_refine_c48a08bf926966e1a04e9b4ebf377ddc @x1 @x9 @x10 @x11 @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_3934ad07a0983c072bcca2d1a371fee3.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-79,79); use=FStar.Tactics.Logic.Lemmas.fst(79,13-79,79)
      (forall ((@x9 Term))
       (! (implies (HasType @x9 @x2) (IsTotFun (ApplyTT @x0 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_3934ad07a0983c072bcca2d1a371fee3.2))
      ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-79,79); use=FStar.Tactics.Logic.Lemmas.fst(79,13-79,79)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x9 @x2) (HasType @x10 @x3))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT @x0 @x9) @x10))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_3934ad07a0983c072bcca2d1a371fee3.3))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_3934ad07a0983c072bcca2d1a371fee3 @x1 @x2 @x3 @x4 @x5 @u6 @u7 @u8)))
    :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_3934ad07a0983c072bcca2d1a371fee3))
  :named FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_3934ad07a0983c072bcca2d1a371fee3))
(declare-fun Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(81,17-81,49); use=FStar.Tactics.Logic.Lemmas.fst(81,17-81,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c))
  :named refinement_kinding_Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(81,17-81,49); use=FStar.Tactics.Logic.Lemmas.fst(81,17-81,49)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Tactics.Logic.Lemmas.fst(81,17-81,49)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Logic.Lemmas.fst(81,17-81,22)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.Tactics.Logic.Lemmas.fst(81,23-81,49); use=FStar.Tactics.Logic.Lemmas.fst(81,17-81,22)
           (implies
            ;; def=FStar.Tactics.Logic.Lemmas.fst(81,24-81,33); use=FStar.Tactics.Logic.Lemmas.fst(81,17-81,22)
            (Valid
             ;; def=FStar.Tactics.Logic.Lemmas.fst(81,24-81,33); use=FStar.Tactics.Logic.Lemmas.fst(81,17-81,22)
             (ApplyTT (ApplyTT (ApplyTT @x2 @x3) @x4) @x5))
            ;; def=FStar.Tactics.Logic.Lemmas.fst(81,38-81,48); use=FStar.Tactics.Logic.Lemmas.fst(81,17-81,22)
            (Valid
             ;; def=FStar.Tactics.Logic.Lemmas.fst(81,38-81,48); use=FStar.Tactics.Logic.Lemmas.fst(81,17-81,22)
             (ApplyTT (ApplyTT (ApplyTT @x6 @x3) @x4) @x5))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(81,17-81,49)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Tactics.Logic.Lemmas.fst(81,17-81,49)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c))
  :named refinement_interpretation_Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c))
; haseq for Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(81,17-81,49); use=FStar.Tactics.Logic.Lemmas.fst(81,17-81,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_53dc1b7e3921d085aba69c5fa3e71d5c))
  :named haseqTm_refine_53dc1b7e3921d085aba69c5fa3e71d5c))
; x: a -> y: b -> z: c -> Lemma (ensures pre x y z ==> post x y z)
(declare-fun
 Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b
 (Term Term Term Term Term Universe Universe Universe)
 Term)
; kinding_Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-81,49); use=FStar.Tactics.Logic.Lemmas.fst(78,13-81,49)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (HasType
     (Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b @x0 @x1 @x2 @x3 @x4 @u5 @u6 @u7)
     (Tm_type (U_max (U_max @u5 @u7) @u6)))
    :pattern
     ((HasType
       (Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b @x0 @x1 @x2 @x3 @x4 @u5 @u6 @u7)
       (Tm_type (U_max (U_max @u5 @u7) @u6))))
    :qid kinding_Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b))
  :named kinding_Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-81,49); use=FStar.Tactics.Logic.Lemmas.fst(78,13-81,49)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe)
     (@u8 Universe)
     (@u9 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b @x2 @x3 @x4 @x5 @x6 @u7 @u8 @u9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b @x2 @x3 @x4 @x5 @x6 @u7 @u8 @u9)))
    :qid FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b))
  :named FStar.Tactics.Logic.Lemmas_pre_typing_Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b))
; interpretation_Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-81,49); use=FStar.Tactics.Logic.Lemmas.fst(78,13-81,49)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b @x1 @x2 @x3 @x4 @x5 @u6 @u7 @u8))
     (and
      ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-81,49); use=FStar.Tactics.Logic.Lemmas.fst(78,13-81,49)
      (forall ((@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and (HasType @x9 @x1) (HasType @x10 @x2) (HasType @x11 @x3))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11)
          (Tm_refine_53dc1b7e3921d085aba69c5fa3e71d5c @x4 @x9 @x10 @x11 @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b.1))
      (IsTotFun @x0)
      ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-81,49); use=FStar.Tactics.Logic.Lemmas.fst(78,13-81,49)
      (forall ((@x9 Term))
       (! (implies (HasType @x9 @x1) (IsTotFun (ApplyTT @x0 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b.2))
      ;; def=FStar.Tactics.Logic.Lemmas.fst(78,13-81,49); use=FStar.Tactics.Logic.Lemmas.fst(78,13-81,49)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x9 @x1) (HasType @x10 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT @x0 @x9) @x10))
        :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b.3))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b @x1 @x2 @x3 @x4 @x5 @u6 @u7 @u8)))
    :qid FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b))
  :named FStar.Tactics.Logic.Lemmas_interpretation_Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b))
(declare-fun Tm_abs_479858fa8d5d3dcec45a300904c22a69 (Term Term Term Universe Term Term Term) Term)
; tot_fun_Tm_abs_479858fa8d5d3dcec45a300904c22a69
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(82,4-82,39); use=FStar.Tactics.Logic.Lemmas.fst(82,4-82,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (and
     (IsTotFun (Tm_abs_479858fa8d5d3dcec45a300904c22a69 @x0 @x1 @x2 @u3 @x4 @x5 @x6))
     ;; def=FStar.Tactics.Logic.Lemmas.fst(82,4-82,39); use=FStar.Tactics.Logic.Lemmas.fst(82,4-82,39)
     (forall ((@x7 Term))
      (! (IsTotFun
        (ApplyTT (Tm_abs_479858fa8d5d3dcec45a300904c22a69 @x0 @x1 @x2 @u3 @x4 @x5 @x6) @x7))
       :pattern
        ((ApplyTT (Tm_abs_479858fa8d5d3dcec45a300904c22a69 @x0 @x1 @x2 @u3 @x4 @x5 @x6) @x7))
       :qid tot_fun_Tm_abs_479858fa8d5d3dcec45a300904c22a69.1)))
    :pattern ((Tm_abs_479858fa8d5d3dcec45a300904c22a69 @x0 @x1 @x2 @u3 @x4 @x5 @x6))
    :qid tot_fun_Tm_abs_479858fa8d5d3dcec45a300904c22a69))
  :named tot_fun_Tm_abs_479858fa8d5d3dcec45a300904c22a69))
; interpretation_Tm_abs_479858fa8d5d3dcec45a300904c22a69
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Logic.Lemmas.fst(82,4-82,39); use=FStar.Tactics.Logic.Lemmas.fst(82,4-82,39)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT (Tm_abs_479858fa8d5d3dcec45a300904c22a69 @x3 @x4 @x5 @u6 @x7 @x8 @x9) @x0)
       @x1)
      @x2)
     (FStar.Classical.move_requires
      @u6
      @x5
      (ApplyTT (ApplyTT @x7 @x0) @x1)
      (ApplyTT (ApplyTT @x8 @x0) @x1)
      (ApplyTT (ApplyTT @x9 @x0) @x1)
      @x2))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (Tm_abs_479858fa8d5d3dcec45a300904c22a69 @x3 @x4 @x5 @u6 @x7 @x8 @x9) @x0)
        @x1)
       @x2))
    :qid interpretation_Tm_abs_479858fa8d5d3dcec45a300904c22a69))
  :named interpretation_Tm_abs_479858fa8d5d3dcec45a300904c22a69))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (c: Type)
;   (pre: (_: a -> _: b -> _: c -> Prims.prop))
;   (post: (_: a -> _: b -> _: c -> Prims.prop))
;   (lem: (x: a -> y: b -> z: c -> FStar.Pervasives.Lemma (requires pre x y z) (ensures post x y z))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (x: a) (y: b) (z: c). pre x y z ==> post x y z) ==> p pure_result) ==>
;     (forall (b: (x: a -> y: b -> z: c -> FStar.Pervasives.Lemma (ensures pre x y z ==> post x y z)))
;       .
;         (fun x y z ->
;             FStar.Classical.move_requires (lem x y) z
;             <:
;             FStar.Pervasives.Lemma (ensures pre x y z ==> post x y z)) ==
;         b ==>
;         (forall (pure_result: Prims.unit).
;             (forall (x: a) (y: b) (z: c). pre x y z ==> post x y z) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lem3_fa’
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
       (HasType @x0 (Tm_type uu___150))
       (HasType @x1 (Tm_type uu___151))
       (HasType @x2 (Tm_type uu___152))
       (HasType
        @x3
        (Tm_arrow_b6c991d3ee17361bc8034a03e3905028 @x0 @x1 @x2 uu___150 uu___151 uu___152))
       (HasType
        @x4
        (Tm_arrow_b6c991d3ee17361bc8034a03e3905028 @x0 @x1 @x2 uu___150 uu___151 uu___152))
       (HasType
        @x5
        (Tm_arrow_3934ad07a0983c072bcca2d1a371fee3 @x3 @x0 @x1 @x2 @x4 uu___150 uu___151 uu___152)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(80,62-84,29)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.Tactics.Logic.Lemmas.fst(80,8-80,60); use=FStar.Tactics.Logic.Lemmas.fst(80,62-84,29)
              (forall ((@x8 Term) (@x9 Term) (@x10 Term))
               (! (implies
                 (and
                  (HasType @x8 @x0)
                  (HasType @x9 @x1)
                  (HasType @x10 @x2)
                  ;; def=FStar.Tactics.Logic.Lemmas.fst(80,35-80,44); use=FStar.Tactics.Logic.Lemmas.fst(80,62-84,29)
                  (Valid
                   ;; def=FStar.Tactics.Logic.Lemmas.fst(80,35-80,44); use=FStar.Tactics.Logic.Lemmas.fst(80,62-84,29)
                   (ApplyTT (ApplyTT (ApplyTT @x3 @x8) @x9) @x10)))
                 ;; def=FStar.Tactics.Logic.Lemmas.fst(80,49-80,59); use=FStar.Tactics.Logic.Lemmas.fst(80,62-84,29)
                 (or
                  label_2
                  ;; def=FStar.Tactics.Logic.Lemmas.fst(80,49-80,59); use=FStar.Tactics.Logic.Lemmas.fst(80,62-84,29)
                  (Valid
                   ;; def=FStar.Tactics.Logic.Lemmas.fst(80,49-80,59); use=FStar.Tactics.Logic.Lemmas.fst(80,62-84,29)
                   (ApplyTT (ApplyTT (ApplyTT @x4 @x8) @x9) @x10))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(80,62-84,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(80,62-84,29)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(80,62-84,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(80,62-84,29)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.Logic.Lemmas.fst(80,62-84,29)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType
              @x7
              (Tm_arrow_49bca33f8c16d9f99aa73cd74ba3560b
               @x0
               @x1
               @x2
               @x3
               @x4
               uu___150
               uu___151
               uu___152))
             ;; def=FStar.Tactics.Logic.Lemmas.fst(81,6-82,39); use=FStar.Tactics.Logic.Lemmas.fst(81,6-82,39)
             (= (Tm_abs_479858fa8d5d3dcec45a300904c22a69 @x0 @x1 @x2 uu___152 @x3 @x4 @x5) @x7))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Logic.Lemmas.fst(84,12-84,26)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 Prims.unit)
                ;; def=FStar.Classical.fsti(252,12-252,56); use=FStar.Tactics.Logic.Lemmas.fst(84,12-84,26)
                (forall ((@x9 Term) (@x10 Term) (@x11 Term))
                 (! (implies
                   (and
                    (HasType @x9 @x0)
                    (HasType @x10 @x1)
                    (HasType @x11 @x2)
                    ;; def=FStar.Tactics.Logic.Lemmas.fst(81,24-81,33); use=FStar.Tactics.Logic.Lemmas.fst(84,12-84,26)
                    (Valid
                     ;; def=FStar.Tactics.Logic.Lemmas.fst(81,24-81,33); use=FStar.Tactics.Logic.Lemmas.fst(84,12-84,26)
                     (ApplyTT (ApplyTT (ApplyTT @x3 @x9) @x10) @x11)))
                   ;; def=FStar.Tactics.Logic.Lemmas.fst(81,38-81,48); use=FStar.Tactics.Logic.Lemmas.fst(84,12-84,26)
                   (Valid
                    ;; def=FStar.Tactics.Logic.Lemmas.fst(81,38-81,48); use=FStar.Tactics.Logic.Lemmas.fst(84,12-84,26)
                    (ApplyTT (ApplyTT (ApplyTT @x4 @x9) @x10) @x11)))
                  :qid @query.6)))
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(84,12-84,26)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Logic.Lemmas.fst(84,12-84,26)
                (ApplyTT @x6 @x8)))
              :qid @query.5)))
           :qid @query.4)))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.lem3_fa, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___34 () Universe)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (a: Type) (b: (_: a -> Prims.prop)) (s: Prims.squash (forall (x: a). b x)) (x: a).
;   (* - Could not prove post-condition *)
;   forall (b: _: Prims.unit{forall (x: a). b x}). s == b ==> b x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let revert_squash’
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
       (HasType @x0 (Tm_type uu___34))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___34))
       (HasType @x2 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b uu___34 @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Tactics.Logic.Lemmas.fst(86,29-86,71)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b uu___34 @x0 @x1))
          ;; def=FStar.Tactics.Logic.Lemmas.fst(86,24-86,35); use=FStar.Tactics.Logic.Lemmas.fst(86,34-86,65)
          (= @x2 @x4))
         ;; def=FStar.Tactics.Logic.Lemmas.fsti(83,42-83,47); use=FStar.Tactics.Logic.Lemmas.fst(86,69-86,71)
         (or
          label_1
          ;; def=FStar.Tactics.Logic.Lemmas.fsti(83,42-83,47); use=FStar.Tactics.Logic.Lemmas.fst(86,69-86,71)
          (Valid
           ;; def=FStar.Tactics.Logic.Lemmas.fsti(83,42-83,47); use=FStar.Tactics.Logic.Lemmas.fst(86,69-86,71)
           (ApplyTT @x1 @x3))))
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

; QUERY ID: (FStar.Tactics.Logic.Lemmas.revert_squash, 1)
; STATUS: unsat
