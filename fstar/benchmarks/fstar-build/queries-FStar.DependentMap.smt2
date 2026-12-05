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

(declare-fun FStar.FunctionalExtensionality.feq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.is_restricted (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain (Universe Universe Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: key -> Type
(declare-fun Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,8-21,41); use=FStar.DependentMap.fst(21,30-21,41)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u2))
     (and
      ;; def=FStar.DependentMap.fst(21,8-21,41); use=FStar.DependentMap.fst(21,30-21,41)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) (Tm_type @u2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.DependentMap_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u2)))
    :qid FStar.DependentMap_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
  :named FStar.DependentMap_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
; interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (ApplyTT @x2 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x1 @x2 @u3 @u4)))
    :qid FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914))
  :named FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914))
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
; Equation for FStar.FunctionalExtensionality.feq
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x2 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x2 @u0 @u1 @x3 @x4 @x5)))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.FunctionalExtensionality.feq))
  :named defn_equation_FStar.FunctionalExtensionality.feq))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.FunctionalExtensionality.feq
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x2)
        ;; def=FStar.FunctionalExtensionality.fsti(48,90-48,100); use=FStar.FunctionalExtensionality.fsti(48,90-48,100)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 @x6)))
       :pattern ((ApplyTT @x4 @x6))
       :pattern ((ApplyTT @x5 @x6))
       :qid equation_FStar.FunctionalExtensionality.feq.1)))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.FunctionalExtensionality.feq))
  :named equation_FStar.FunctionalExtensionality.feq))
; Equation for FStar.FunctionalExtensionality.is_restricted
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(94,4-94,17); use=FStar.FunctionalExtensionality.fsti(94,4-94,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4)
     (Prims.eq2
      (U_max @u1 @u0)
      (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
      @x4))
    :pattern ((FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.FunctionalExtensionality.is_restricted))
  :named equation_FStar.FunctionalExtensionality.is_restricted))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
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
; interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u2 @u3 @x4 @x5 @x6) @x0)
     (Prims.eq2 @u3 (ApplyTT @x4 @x0) (ApplyTT @x5 @x0) (ApplyTT @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
  :named interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
; kinding_Tm_arrow_505f8adb466dc430d209c7de298af914
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_505f8adb466dc430d209c7de298af914))
  :named kinding_Tm_arrow_505f8adb466dc430d209c7de298af914))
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
; kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,8-21,41); use=FStar.DependentMap.fst(21,30-21,41)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1) (Tm_type (U_succ @u1)))
    :pattern ((HasType (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1) (Tm_type (U_succ @u1))))
    :qid kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
  :named kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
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
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall @u0 @x1 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u0 @u2 @x3 @x4 @x5)))
     ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x1)
        ;; def=FStar.FunctionalExtensionality.fsti(48,90-48,100); use=FStar.FunctionalExtensionality.fsti(48,90-48,100)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 @x6)))
       :pattern ((ApplyTT @x4 @x6))
       :pattern ((ApplyTT @x5 @x6))
       :qid l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97.1)))
    :pattern
     ((Valid
       (Prims.l_Forall @u0 @x1 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u0 @u2 @x3 @x4 @x5))))
    :qid l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97))
  :named l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97))
; Lemma: FStar.FunctionalExtensionality.extensionality
;;; Fact-ids: Name FStar.FunctionalExtensionality.extensionality; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(133,21-133,72); use=FStar.FunctionalExtensionality.fsti(133,21-133,72)
     (iff
      ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.FunctionalExtensionality.fsti(133,22-133,35)
      (Valid
       ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.FunctionalExtensionality.fsti(133,22-133,35)
       (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
      ;; def=FStar.FunctionalExtensionality.fsti(133,41-133,71); use=FStar.FunctionalExtensionality.fsti(133,41-133,71)
      (=
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x5))))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.FunctionalExtensionality.extensionality))
  :named lemma_FStar.FunctionalExtensionality.extensionality))
; Lemma: FStar.FunctionalExtensionality.feq_on_domain
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(80,12-80,35); use=FStar.FunctionalExtensionality.fsti(80,12-80,35)
     (Valid
      ;; def=FStar.FunctionalExtensionality.fsti(80,12-80,35); use=FStar.FunctionalExtensionality.fsti(80,12-80,35)
      (FStar.FunctionalExtensionality.feq
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
       @x4)))
    :pattern ((FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
    :qid lemma_FStar.FunctionalExtensionality.feq_on_domain))
  :named lemma_FStar.FunctionalExtensionality.feq_on_domain))
; Lemma: FStar.FunctionalExtensionality.idempotence_on_domain
;;; Fact-ids: Name FStar.FunctionalExtensionality.idempotence_on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(84,12-84,58); use=FStar.FunctionalExtensionality.fsti(84,12-84,58)
     (=
      (FStar.FunctionalExtensionality.on_domain
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)))
    :pattern
     ((FStar.FunctionalExtensionality.on_domain
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)))
    :qid lemma_FStar.FunctionalExtensionality.idempotence_on_domain))
  :named lemma_FStar.FunctionalExtensionality.idempotence_on_domain))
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
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.FunctionalExtensionality.feq))
  :named typing_FStar.FunctionalExtensionality.feq))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(94,4-94,17); use=FStar.FunctionalExtensionality.fsti(94,4-94,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.is_restricted))
  :named typing_FStar.FunctionalExtensionality.is_restricted))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(74,4-74,13); use=FStar.FunctionalExtensionality.fsti(74,4-74,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
      (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
    :pattern ((FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.on_domain))
  :named typing_FStar.FunctionalExtensionality.on_domain))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x0 @u1 @u2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x0 @u1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
  :named typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
(push) ;; push{1
; universe local constant
(declare-fun uu___34 () Universe)
(declare-fun label_1 () Bool)

; k: key -> value k
(declare-fun Tm_arrow_0e3084191091a309744bcd4f7e969983 (Term Term Universe) Term)
; kinding_Tm_arrow_0e3084191091a309744bcd4f7e969983
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(23,13-23,82); use=FStar.DependentMap.fst(23,62-23,82)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_0e3084191091a309744bcd4f7e969983))
  :named kinding_Tm_arrow_0e3084191091a309744bcd4f7e969983))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(23,13-23,82); use=FStar.DependentMap.fst(23,62-23,82)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x2 @x3 @u4)))
    :qid FStar.DependentMap_pre_typing_Tm_arrow_0e3084191091a309744bcd4f7e969983))
  :named FStar.DependentMap_pre_typing_Tm_arrow_0e3084191091a309744bcd4f7e969983))
; interpretation_Tm_arrow_0e3084191091a309744bcd4f7e969983
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(23,13-23,82); use=FStar.DependentMap.fst(23,62-23,82)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x1 @x2 @u3))
     (and
      ;; def=FStar.DependentMap.fst(23,13-23,82); use=FStar.DependentMap.fst(23,62-23,82)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (ApplyTT @x2 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.DependentMap_interpretation_Tm_arrow_0e3084191091a309744bcd4f7e969983.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x1 @x2 @u3)))
    :qid FStar.DependentMap_interpretation_Tm_arrow_0e3084191091a309744bcd4f7e969983))
  :named FStar.DependentMap_interpretation_Tm_arrow_0e3084191091a309744bcd4f7e969983))
; Encoding query formula : forall (key: Prims.eqtype) (value: (_: key -> Type)) (f: (k: key -> value k)).
;   (* - Could not prove post-condition *)
;   FStar.FunctionalExtensionality.is_restricted key (FStar.FunctionalExtensionality.on_domain key f)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let create’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___34))
       (HasType @x2 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x0 @x1 uu___34)))
      ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(24,39-24,56)
      (or
       label_1
       ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(24,39-24,56)
       (Valid
        ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(24,39-24,56)
        (FStar.FunctionalExtensionality.is_restricted
         U_zero
         uu___34
         @x0
         @x1
         (FStar.FunctionalExtensionality.on_domain U_zero uu___34 @x0 @x1 @x2)))))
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

; QUERY ID: (FStar.DependentMap.create, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.DependentMap.Mkt (Universe Term Term Term) Term)
; Projector
(declare-fun FStar.DependentMap.Mkt_@0 (Term) Universe)
; Projector
(declare-fun FStar.DependentMap.Mkt_@key (Term) Term)
; Projector
(declare-fun FStar.DependentMap.Mkt_@mappings (Term) Term)
; Projector
(declare-fun FStar.DependentMap.Mkt_@value (Term) Term)
(declare-fun FStar.DependentMap.__proj__Mkt__item__mappings (Universe Term Term Term) Term)
(declare-fun FStar.DependentMap.__proj__Mkt__item__mappings@tok (Universe) Term)
(declare-fun FStar.DependentMap.create (Universe Term Term Term) Term)
(declare-fun FStar.DependentMap.sel (Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.DependentMap.t (Universe Term Term) Term)
; token
(declare-fun FStar.DependentMap.t@tok (Universe) Term)
(declare-fun FStar.FunctionalExtensionality.restricted_t (Universe Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; k: key -> value k
(declare-fun Tm_arrow_0e3084191091a309744bcd4f7e969983 (Term Term Universe) Term)
; projectee: t key value -> F.restricted_t key value
(declare-fun Tm_arrow_864c76f4434cb7ad04a4c9af638701f3 (Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.DependentMap.Mkt ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 115)
  (=
   __@x0
   (FStar.DependentMap.Mkt
    (FStar.DependentMap.Mkt_@0 __@x0)
    (FStar.DependentMap.Mkt_@key __@x0)
    (FStar.DependentMap.Mkt_@value __@x0)
    (FStar.DependentMap.Mkt_@mappings __@x0)))))
; kick_partial_app
;;; Fact-ids: Name FStar.DependentMap.sel; Namespace FStar.DependentMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.DependentMap.__proj__Mkt__item__mappings@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_078447aac9ef10fd7fcf11d7d25b7fa9))
  :named @kick_partial_app_078447aac9ef10fd7fcf11d7d25b7fa9))
; interpretation_Tm_arrow_0e3084191091a309744bcd4f7e969983
;;; Fact-ids: Name FStar.DependentMap.create; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(44,13-44,82); use=FStar.DependentMap.fsti(44,62-44,65)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x1 @x2 @u3))
     (and
      ;; def=FStar.DependentMap.fsti(44,13-44,82); use=FStar.DependentMap.fsti(44,62-44,65)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (ApplyTT @x2 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.DependentMap_interpretation_Tm_arrow_0e3084191091a309744bcd4f7e969983.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x1 @x2 @u3)))
    :qid FStar.DependentMap_interpretation_Tm_arrow_0e3084191091a309744bcd4f7e969983))
  :named FStar.DependentMap_interpretation_Tm_arrow_0e3084191091a309744bcd4f7e969983))
; interpretation_Tm_arrow_864c76f4434cb7ad04a4c9af638701f3
;;; Fact-ids: Name FStar.DependentMap.__proj__Mkt__item__mappings; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,5-21,81); use=FStar.DependentMap.fst(21,5-21,81)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_864c76f4434cb7ad04a4c9af638701f3 @u1))
     (and
      ;; def=FStar.DependentMap.fst(21,5-21,81); use=FStar.DependentMap.fst(21,5-21,81)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
          (HasType @x4 (FStar.DependentMap.t @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (FStar.FunctionalExtensionality.restricted_t U_zero @u1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.DependentMap_interpretation_Tm_arrow_864c76f4434cb7ad04a4c9af638701f3.1))
      (IsTotFun @x0)
      ;; def=FStar.DependentMap.fst(21,5-21,81); use=FStar.DependentMap.fst(21,5-21,81)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.DependentMap_interpretation_Tm_arrow_864c76f4434cb7ad04a4c9af638701f3.2))
      ;; def=FStar.DependentMap.fst(21,5-21,81); use=FStar.DependentMap.fst(21,5-21,81)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.DependentMap_interpretation_Tm_arrow_864c76f4434cb7ad04a4c9af638701f3.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_864c76f4434cb7ad04a4c9af638701f3 @u1)))
    :qid FStar.DependentMap_interpretation_Tm_arrow_864c76f4434cb7ad04a4c9af638701f3))
  :named FStar.DependentMap_interpretation_Tm_arrow_864c76f4434cb7ad04a4c9af638701f3))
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
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 115 (Term_constr_id (FStar.DependentMap.Mkt @u0 @x1 @x2 @x3)))
    :pattern ((FStar.DependentMap.Mkt @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.DependentMap.Mkt))
  :named constructor_distinct_FStar.DependentMap.Mkt))
; Constructor distinct
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 106 (Term_constr_id (FStar.DependentMap.t @u0 @x1 @x2)))
    :pattern ((FStar.DependentMap.t @u0 @x1 @x2))
    :qid constructor_distinct_FStar.DependentMap.t))
  :named constructor_distinct_FStar.DependentMap.t))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.DependentMap.Mkt @u1 @x2 @x3 @x4)
      (FStar.DependentMap.t @u1 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x5 Prims.eqtype)
      (HasTypeFuel @u0 @x6 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x5 @u1))
      (HasTypeFuel @u0 @x4 (FStar.FunctionalExtensionality.restricted_t U_zero @u1 @x5 @x6))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.DependentMap.Mkt @u1 @x2 @x3 @x4)
       (FStar.DependentMap.t @u1 @x5 @x6)))
    :qid data_elim_FStar.DependentMap.Mkt))
  :named data_elim_FStar.DependentMap.Mkt))
; data constructor typing intro
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 Prims.eqtype)
      (HasTypeFuel @u0 @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
      (HasTypeFuel @u0 @x4 (FStar.FunctionalExtensionality.restricted_t U_zero @u1 @x2 @x3)))
     (HasTypeFuel @u0 (FStar.DependentMap.Mkt @u1 @x2 @x3 @x4) (FStar.DependentMap.t @u1 @x2 @x3)))
    :pattern
     ((HasTypeFuel @u0 (FStar.DependentMap.Mkt @u1 @x2 @x3 @x4) (FStar.DependentMap.t @u1 @x2 @x3)))
    :qid data_typing_intro_FStar.DependentMap.Mkt@tok))
  :named data_typing_intro_FStar.DependentMap.Mkt@tok))
; Equation for FStar.DependentMap.create
;;; Fact-ids: Name FStar.DependentMap.create; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(23,4-23,10); use=FStar.DependentMap.fst(23,4-23,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.DependentMap.create @u0 @x1 @x2 @x3)
     (FStar.DependentMap.Mkt
      @u0
      @x1
      @x2
      (FStar.FunctionalExtensionality.on_domain U_zero @u0 @x1 @x2 @x3)))
    :pattern ((FStar.DependentMap.create @u0 @x1 @x2 @x3))
    :qid equation_FStar.DependentMap.create))
  :named equation_FStar.DependentMap.create))
; Equation for FStar.DependentMap.sel
;;; Fact-ids: Name FStar.DependentMap.sel; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(26,4-26,7); use=FStar.DependentMap.fst(26,4-26,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.DependentMap.sel @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.DependentMap.__proj__Mkt__item__mappings@tok @u0) @x1) @x2)
       @x3)
      @x4))
    :pattern ((FStar.DependentMap.sel @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.DependentMap.sel))
  :named equation_FStar.DependentMap.sel))
; Equation for FStar.FunctionalExtensionality.restricted_t
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,4-102,16); use=FStar.FunctionalExtensionality.fsti(102,4-102,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3)
     (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3))
    :pattern ((FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3))
    :qid equation_FStar.FunctionalExtensionality.restricted_t))
  :named equation_FStar.FunctionalExtensionality.restricted_t))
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
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! (forall ((@u0 Universe))
   (! (= 107 (Term_constr_id (FStar.DependentMap.t@tok @u0)))
    :pattern ((FStar.DependentMap.t@tok @u0))
    :qid fresh_token_FStar.DependentMap.t@tok))
  :named fresh_token_FStar.DependentMap.t@tok))
; inversion axiom
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.DependentMap.t @u2 @x3 @x4))
     (and
      (is-FStar.DependentMap.Mkt @x1)
      (= @u2 (FStar.DependentMap.Mkt_@0 @x1))
      (= @x3 (FStar.DependentMap.Mkt_@key @x1))
      (= @x4 (FStar.DependentMap.Mkt_@value @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.DependentMap.t @u2 @x3 @x4)))
    :qid fuel_guarded_inversion_FStar.DependentMap.t))
  :named fuel_guarded_inversion_FStar.DependentMap.t))
; function token typing
;;; Fact-ids: Name FStar.DependentMap.__proj__Mkt__item__mappings; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,48-21,56); use=FStar.DependentMap.fst(21,48-21,56)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.DependentMap.__proj__Mkt__item__mappings@tok @u0)
     (Tm_arrow_864c76f4434cb7ad04a4c9af638701f3 @u0))
    :pattern ((FStar.DependentMap.__proj__Mkt__item__mappings@tok @u0))
    :qid function_token_typing_FStar.DependentMap.__proj__Mkt__item__mappings))
  :named function_token_typing_FStar.DependentMap.__proj__Mkt__item__mappings))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_a94de11175d00fdbbdf07b37c09f231c
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)))
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u1 @u0) (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named haseqTm_refine_a94de11175d00fdbbdf07b37c09f231c))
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
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! (and
   ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.DependentMap.t@tok @u0))
     :pattern ((FStar.DependentMap.t@tok @u0))
     :qid kinding_FStar.DependentMap.t@tok))
   ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.DependentMap.t@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.DependentMap.t@tok @u0) @x1))
     :qid kinding_FStar.DependentMap.t@tok.1))
   ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x1 Prims.eqtype)
       (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0)))
      (HasType (FStar.DependentMap.t @u0 @x1 @x2) (Tm_type @u0)))
     :pattern ((FStar.DependentMap.t @u0 @x1 @x2))
     :qid kinding_FStar.DependentMap.t@tok.2)))
  :named kinding_FStar.DependentMap.t@tok))
; kinding_Tm_arrow_0e3084191091a309744bcd4f7e969983
;;; Fact-ids: Name FStar.DependentMap.create; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(44,13-44,82); use=FStar.DependentMap.fsti(44,62-44,65)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_0e3084191091a309744bcd4f7e969983))
  :named kinding_Tm_arrow_0e3084191091a309744bcd4f7e969983))
; kinding_Tm_arrow_864c76f4434cb7ad04a4c9af638701f3
;;; Fact-ids: Name FStar.DependentMap.__proj__Mkt__item__mappings; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,5-21,81); use=FStar.DependentMap.fst(21,5-21,81)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_864c76f4434cb7ad04a4c9af638701f3 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_864c76f4434cb7ad04a4c9af638701f3 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_864c76f4434cb7ad04a4c9af638701f3))
  :named kinding_Tm_arrow_864c76f4434cb7ad04a4c9af638701f3))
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
;;; Fact-ids: Name FStar.DependentMap.__proj__Mkt__item__mappings; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,48-21,56); use=FStar.DependentMap.fst(21,48-21,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
     (FStar.DependentMap.Mkt_@mappings @x3))
    :pattern ((FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
    :qid proj_equation_FStar.DependentMap.Mkt_@mappings))
  :named proj_equation_FStar.DependentMap.Mkt_@mappings))
; Projection inverse
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.DependentMap.Mkt_@0 (FStar.DependentMap.Mkt @u0 @x1 @x2 @x3)) @u0)
    :pattern ((FStar.DependentMap.Mkt @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.DependentMap.Mkt_@0))
  :named projection_inverse_FStar.DependentMap.Mkt_@0))
; Projection inverse
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.DependentMap.Mkt_@key (FStar.DependentMap.Mkt @u0 @x1 @x2 @x3)) @x1)
    :pattern ((FStar.DependentMap.Mkt @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.DependentMap.Mkt_@key))
  :named projection_inverse_FStar.DependentMap.Mkt_@key))
; Projection inverse
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.DependentMap.Mkt_@mappings (FStar.DependentMap.Mkt @u0 @x1 @x2 @x3)) @x3)
    :pattern ((FStar.DependentMap.Mkt @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.DependentMap.Mkt_@mappings))
  :named projection_inverse_FStar.DependentMap.Mkt_@mappings))
; Projection inverse
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.DependentMap.Mkt_@value (FStar.DependentMap.Mkt @u0 @x1 @x2 @x3)) @x2)
    :pattern ((FStar.DependentMap.Mkt @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.DependentMap.Mkt_@value))
  :named projection_inverse_FStar.DependentMap.Mkt_@value))
; refinement_interpretation
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x4 @x5 @u2 @u3))
      ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.FunctionalExtensionality.fsti(102,60-102,77)
      (Valid
       ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.FunctionalExtensionality.fsti(102,60-102,77)
       (FStar.FunctionalExtensionality.is_restricted @u2 @u3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named refinement_interpretation_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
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
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u1 @u0))))
    :qid refinement_kinding_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named refinement_kinding_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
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
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.DependentMap.Mkt @u1 @x2 @x3 @x4)
      (FStar.DependentMap.t @u1 @x5 @x6))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x4
       (FStar.DependentMap.Mkt @u1 @x2 @x3 @x4))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.DependentMap.Mkt @u1 @x2 @x3 @x4)
       (FStar.DependentMap.t @u1 @x5 @x6)))
    :qid subterm_ordering_FStar.DependentMap.Mkt))
  :named subterm_ordering_FStar.DependentMap.Mkt))
; Name-token correspondence
;;; Fact-ids: Name FStar.DependentMap.__proj__Mkt__item__mappings; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,48-21,56); use=FStar.DependentMap.fst(21,48-21,56)
  (forall ((@u0 Universe))
   (! ;; def=FStar.DependentMap.fst(21,48-21,56); use=FStar.DependentMap.fst(21,48-21,56)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.DependentMap.__proj__Mkt__item__mappings@tok @u0) @x1) @x2)
        @x3)
       (FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.DependentMap.__proj__Mkt__item__mappings@tok @u0) @x1) @x2)
         @x3))
      :pattern ((FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.DependentMap.__proj__Mkt__item__mappings.1))
    :pattern ((FStar.DependentMap.__proj__Mkt__item__mappings@tok @u0))
    :qid token_correspondence_FStar.DependentMap.__proj__Mkt__item__mappings))
  :named token_correspondence_FStar.DependentMap.__proj__Mkt__item__mappings))
; name-token correspondence
;;; Fact-ids: Name FStar.DependentMap.t; Namespace FStar.DependentMap; Name FStar.DependentMap.Mkt; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,5-21,6); use=FStar.DependentMap.fst(21,5-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.DependentMap.t@tok @u0) @x1) @x2)
     (FStar.DependentMap.t @u0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (FStar.DependentMap.t@tok @u0) @x1) @x2))
    :pattern ((FStar.DependentMap.t @u0 @x1 @x2))
    :qid token_correspondence_FStar.DependentMap.t@tok))
  :named token_correspondence_FStar.DependentMap.t@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.DependentMap.__proj__Mkt__item__mappings; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(21,48-21,56); use=FStar.DependentMap.fst(21,48-21,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 (FStar.DependentMap.t @u0 @x1 @x2)))
     (HasType
      (FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
      (FStar.FunctionalExtensionality.restricted_t U_zero @u0 @x1 @x2)))
    :pattern ((FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
    :qid typing_FStar.DependentMap.__proj__Mkt__item__mappings))
  :named typing_FStar.DependentMap.__proj__Mkt__item__mappings))
; free var typing
;;; Fact-ids: Name FStar.DependentMap.create; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(23,4-23,10); use=FStar.DependentMap.fst(23,4-23,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x1 @x2 @u0)))
     (HasType (FStar.DependentMap.create @u0 @x1 @x2 @x3) (FStar.DependentMap.t @u0 @x1 @x2)))
    :pattern ((FStar.DependentMap.create @u0 @x1 @x2 @x3))
    :qid typing_FStar.DependentMap.create))
  :named typing_FStar.DependentMap.create))
; free var typing
;;; Fact-ids: Name FStar.DependentMap.sel; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(26,4-26,7); use=FStar.DependentMap.fst(26,4-26,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 (FStar.DependentMap.t @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.DependentMap.sel @u0 @x1 @x2 @x3 @x4) (ApplyTT @x2 @x4)))
    :pattern ((FStar.DependentMap.sel @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.DependentMap.sel))
  :named typing_FStar.DependentMap.sel))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,4-102,16); use=FStar.FunctionalExtensionality.fsti(102,4-102,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0)))
     (HasType
      (FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3)
      (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3))
    :qid typing_FStar.FunctionalExtensionality.restricted_t))
  :named typing_FStar.FunctionalExtensionality.restricted_t))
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
(declare-fun uu___119 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (key: Prims.eqtype) (value: (_: key -> Type)) (f: (k: key -> value k)) (k: key).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.DependentMap.sel (FStar.DependentMap.create f) k == f k ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_create’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___119))
       (HasType @x2 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x0 @x1 uu___119))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(32,48-32,50)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.DependentMap.fst(31,15-31,52); use=FStar.DependentMap.fst(32,48-32,50)
              (or
               label_2
               ;; def=FStar.DependentMap.fst(31,15-31,52); use=FStar.DependentMap.fst(32,48-32,50)
               (=
                (FStar.DependentMap.sel
                 uu___119
                 @x0
                 @x1
                 (FStar.DependentMap.create uu___119 @x0 @x1 @x2)
                 @x3)
                (ApplyTT @x2 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(32,48-32,50)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(32,48-32,50)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(32,48-32,50)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(32,48-32,50)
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

; QUERY ID: (FStar.DependentMap.sel_create, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.bool () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___45 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.DependentMap.__proj__Mkt__item__mappings@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_ecd4307bfca0c583e774f30cecfd5b5e))
  :named @kick_partial_app_ecd4307bfca0c583e774f30cecfd5b5e))

(declare-fun Tm_abs_e6613b0caaea631202b83cb702b4dc31 (Term Term Universe Term Term Term) Term)
; typing_Tm_abs_e6613b0caaea631202b83cb702b4dc31
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(36,42-36,77); use=FStar.DependentMap.fst(36,42-36,77)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_e6613b0caaea631202b83cb702b4dc31 @x0 @x1 @u2 @x3 @x4 @x5)
     (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x0 @x1 @u2))
    :pattern ((Tm_abs_e6613b0caaea631202b83cb702b4dc31 @x0 @x1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_e6613b0caaea631202b83cb702b4dc31))
  :named typing_Tm_abs_e6613b0caaea631202b83cb702b4dc31))
; interpretation_Tm_abs_e6613b0caaea631202b83cb702b4dc31
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(36,42-36,77); use=FStar.DependentMap.fst(36,42-36,77)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_e6613b0caaea631202b83cb702b4dc31 @x1 @x2 @u3 @x4 @x5 @x6) @x0)
     (let ((@lb7 (Prims.op_Equality @x1 @x0 @x6)))
      (ite
       (= @lb7 (BoxBool true))
       @x4
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.DependentMap.__proj__Mkt__item__mappings@tok @u3) @x1) @x2)
         @x5)
        @x0))))
    :pattern ((ApplyTT (Tm_abs_e6613b0caaea631202b83cb702b4dc31 @x1 @x2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_e6613b0caaea631202b83cb702b4dc31))
  :named interpretation_Tm_abs_e6613b0caaea631202b83cb702b4dc31))






; Encoding query formula : forall (key: Prims.eqtype)
;   (value: (_: key -> Type))
;   (m: FStar.DependentMap.t key value)
;   (k: key)
;   (v: value k).
;   (* - Could not prove post-condition *)
;   (forall (k': key).
;       (* - Could not prove post-condition *)
;       forall (k: Prims.pure_post (value k')).
;         (forall (x: value k'). {:pattern Prims.guard_free (k x)} k x) ==> k' = k == true ==> k == k'
;   ) /\
;   (forall (any_result: (x: key -> value x)).
;       (fun k' ->
;           (match k' = k with
;             | true -> v
;             | _ -> m.mappings k')
;           <:
;           value k') ==
;       any_result ==>
;       (forall (any_result: (x: key -> value x)).
;           FStar.FunctionalExtensionality.on_domain key
;             (fun k' ->
;                 (match k' = k with
;                   | true -> v
;                   | _ -> m.mappings k')
;                 <:
;                 value k') ==
;           any_result ==>
;           FStar.FunctionalExtensionality.is_restricted key
;             (FStar.FunctionalExtensionality.on_domain key
;                 (fun k' ->
;                     (match k' = k with
;                       | true -> v
;                       | _ -> m.mappings k')
;                     <:
;                     value k'))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let upd’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___45))
       (HasType @x2 (FStar.DependentMap.t uu___45 @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (ApplyTT @x1 @x3)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.DependentMap.fst(36,4-36,78)
      (and
       ;; def=FStar.DependentMap.fst(36,4-36,78); use=FStar.DependentMap.fst(36,4-36,78)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 @x0)
          ;; def=FStar.DependentMap.fst(36,4-36,78); use=FStar.DependentMap.fst(36,4-36,78)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Prims.pure_post uu___45 (ApplyTT @x1 @x5)))
              ;; def=Prims.fst(368,29-368,90); use=FStar.DependentMap.fst(36,42-36,77)
              (forall ((@x7 Term))
               (! ;; def=Prims.fst(368,86-368,89); use=FStar.DependentMap.fst(36,42-36,77)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.DependentMap.fst(36,42-36,77)
                 (ApplyTT @x6 @x7))
                :pattern ((ApplyTT @x6 @x7))
                :qid @query.3))
              ;; def=FStar.DependentMap.fst(36,45-36,51); use=FStar.DependentMap.fst(36,45-36,51)
              (= (Prims.op_Equality @x0 @x5 @x3) (BoxBool true)))
             ;; def=FStar.DependentMap.fst(34,69-36,38); use=FStar.DependentMap.fst(36,57-36,58)
             (or
              label_1
              ;; def=FStar.DependentMap.fst(34,69-36,38); use=FStar.DependentMap.fst(36,57-36,58)
              (= @x3 @x5)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.DependentMap.fst(36,4-36,78)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x0 @x1 uu___45))
           ;; def=FStar.FunctionalExtensionality.fsti(74,66-74,67); use=FStar.DependentMap.fst(36,4-36,78)
           (= (Tm_abs_e6613b0caaea631202b83cb702b4dc31 @x0 @x1 uu___45 @x4 @x2 @x3) @x5))
          ;; def=Prims.fst(419,66-419,102); use=FStar.DependentMap.fst(36,4-36,78)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x0 @x1 uu___45))
              ;; def=FStar.DependentMap.fst(21,57-36,78); use=FStar.DependentMap.fst(36,4-36,78)
              (=
               (FStar.FunctionalExtensionality.on_domain
                U_zero
                uu___45
                @x0
                @x1
                (Tm_abs_e6613b0caaea631202b83cb702b4dc31 @x0 @x1 uu___45 @x4 @x2 @x3))
               @x6))
             ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(36,15-36,78)
             (or
              label_2
              ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(36,15-36,78)
              (Valid
               ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(36,15-36,78)
               (FStar.FunctionalExtensionality.is_restricted
                U_zero
                uu___45
                @x0
                @x1
                (FStar.FunctionalExtensionality.on_domain
                 U_zero
                 uu___45
                 @x0
                 @x1
                 (Tm_abs_e6613b0caaea631202b83cb702b4dc31 @x0 @x1 uu___45 @x4 @x2 @x3))))))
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

; QUERY ID: (FStar.DependentMap.upd, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.DependentMap.upd (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_e6613b0caaea631202b83cb702b4dc31 (Term Term Universe Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.DependentMap.upd; Namespace FStar.DependentMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.DependentMap.__proj__Mkt__item__mappings@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_9ba4ab380d26125a79495b0905f159e9))
  :named @kick_partial_app_9ba4ab380d26125a79495b0905f159e9))
; Equation for FStar.DependentMap.upd
;;; Fact-ids: Name FStar.DependentMap.upd; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(34,4-34,7); use=FStar.DependentMap.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.DependentMap.upd @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.DependentMap.Mkt
      @u0
      @x1
      @x2
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u0
       @x1
       @x2
       (Tm_abs_e6613b0caaea631202b83cb702b4dc31 @x1 @x2 @u0 @x5 @x3 @x4))))
    :pattern ((FStar.DependentMap.upd @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.DependentMap.upd))
  :named equation_FStar.DependentMap.upd))
; interpretation_Tm_abs_e6613b0caaea631202b83cb702b4dc31
;;; Fact-ids: Name FStar.DependentMap.upd; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(36,42-36,77); use=FStar.DependentMap.fst(36,42-36,77)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_e6613b0caaea631202b83cb702b4dc31 @x1 @x2 @u3 @x4 @x5 @x6) @x0)
     (let ((@lb7 (Prims.op_Equality @x1 @x0 @x6)))
      (ite
       (= @lb7 (BoxBool true))
       @x4
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.DependentMap.__proj__Mkt__item__mappings@tok @u3) @x1) @x2)
         @x5)
        @x0))))
    :pattern ((ApplyTT (Tm_abs_e6613b0caaea631202b83cb702b4dc31 @x1 @x2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_e6613b0caaea631202b83cb702b4dc31))
  :named interpretation_Tm_abs_e6613b0caaea631202b83cb702b4dc31))
; free var typing
;;; Fact-ids: Name FStar.DependentMap.upd; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(34,4-34,7); use=FStar.DependentMap.fst(34,4-34,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 (FStar.DependentMap.t @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 (ApplyTT @x2 @x4)))
     (HasType (FStar.DependentMap.upd @u0 @x1 @x2 @x3 @x4 @x5) (FStar.DependentMap.t @u0 @x1 @x2)))
    :pattern ((FStar.DependentMap.upd @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.DependentMap.upd))
  :named typing_FStar.DependentMap.upd))
; typing_Tm_abs_e6613b0caaea631202b83cb702b4dc31
;;; Fact-ids: Name FStar.DependentMap.upd; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(36,42-36,77); use=FStar.DependentMap.fst(36,42-36,77)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_e6613b0caaea631202b83cb702b4dc31 @x0 @x1 @u2 @x3 @x4 @x5)
     (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x0 @x1 @u2))
    :pattern ((Tm_abs_e6613b0caaea631202b83cb702b4dc31 @x0 @x1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_e6613b0caaea631202b83cb702b4dc31))
  :named typing_Tm_abs_e6613b0caaea631202b83cb702b4dc31))
(push) ;; push{1
; universe local constant
(declare-fun uu___115 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (key: Prims.eqtype)
;   (value: (_: key -> Type))
;   (m: FStar.DependentMap.t key value)
;   (k: key)
;   (v: value k).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.DependentMap.sel (FStar.DependentMap.upd m k v) k == v ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_upd_same’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___115))
       (HasType @x2 (FStar.DependentMap.t uu___115 @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (ApplyTT @x1 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(39,2-39,4)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.DependentMap.fsti(65,21-65,45); use=FStar.DependentMap.fst(39,2-39,4)
              (or
               label_2
               ;; def=FStar.DependentMap.fsti(65,21-65,45); use=FStar.DependentMap.fst(39,2-39,4)
               (=
                (FStar.DependentMap.sel
                 uu___115
                 @x0
                 @x1
                 (FStar.DependentMap.upd uu___115 @x0 @x1 @x2 @x3 @x4)
                 @x3)
                @x4)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(39,2-39,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(39,2-39,4)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(39,2-39,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(39,2-39,4)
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

; QUERY ID: (FStar.DependentMap.sel_upd_same, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.DependentMap.sel_upd_same
;;; Fact-ids: Name FStar.DependentMap.sel_upd_same; Namespace FStar.DependentMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 (FStar.DependentMap.t @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 (ApplyTT @x2 @x4)))
     ;; def=FStar.DependentMap.fsti(65,21-65,45); use=FStar.DependentMap.fst(38,4-38,16)
     (=
      (FStar.DependentMap.sel @u0 @x1 @x2 (FStar.DependentMap.upd @u0 @x1 @x2 @x3 @x4 @x5) @x4)
      @x5))
    :pattern
     ((FStar.DependentMap.sel @u0 @x1 @x2 (FStar.DependentMap.upd @u0 @x1 @x2 @x3 @x4 @x5) @x4))
    :qid lemma_FStar.DependentMap.sel_upd_same))
  :named lemma_FStar.DependentMap.sel_upd_same))
(push) ;; push{1
; universe local constant
(declare-fun uu___136 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (key: Prims.eqtype)
;   (value: (_: key -> Type))
;   (m: FStar.DependentMap.t key value)
;   (k: key)
;   (v: value k)
;   (k': key).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     k' <> k /\
;     (forall (pure_result: Prims.unit).
;         FStar.DependentMap.sel (FStar.DependentMap.upd m k v) k' == FStar.DependentMap.sel m k' ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_upd_other’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___136))
       (HasType @x2 (FStar.DependentMap.t uu___136 @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (ApplyTT @x1 @x3))
       (HasType @x5 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.DependentMap.fsti(80,22-80,31); use=FStar.DependentMap.fst(48,7-48,9)
          (not (= @x5 @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(48,7-48,9)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.DependentMap.fsti(81,15-81,47); use=FStar.DependentMap.fst(48,7-48,9)
              (or
               label_2
               ;; def=FStar.DependentMap.fsti(81,15-81,47); use=FStar.DependentMap.fst(48,7-48,9)
               (=
                (FStar.DependentMap.sel
                 uu___136
                 @x0
                 @x1
                 (FStar.DependentMap.upd uu___136 @x0 @x1 @x2 @x3 @x4)
                 @x5)
                (FStar.DependentMap.sel uu___136 @x0 @x1 @x2 @x5))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(48,7-48,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(48,7-48,9)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(48,7-48,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(48,7-48,9)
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

; QUERY ID: (FStar.DependentMap.sel_upd_other, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.DependentMap.equal (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9 (Term Universe Term Term Term) Term)
; k: key -> Prims.GTot prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.DependentMap.equal; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(50,12-50,15); use=FStar.DependentMap.fst(50,63-51,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1))
     (and
      ;; def=FStar.DependentMap.fst(50,12-50,15); use=FStar.DependentMap.fst(50,63-51,10)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.DependentMap_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1)))
    :qid FStar.DependentMap_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.DependentMap_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; Equation for FStar.DependentMap.equal
;;; Fact-ids: Name FStar.DependentMap.equal; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(50,4-50,9); use=FStar.DependentMap.fst(50,4-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.DependentMap.equal @u0 @x1 @x2 @x3 @x4)
     (Prims.l_Forall U_zero @x1 (Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9 @x1 @u0 @x2 @x3 @x4)))
    :pattern ((FStar.DependentMap.equal @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_FStar.DependentMap.equal))
  :named defn_equation_FStar.DependentMap.equal))
; Equation for FStar.DependentMap.equal
;;; Fact-ids: Name FStar.DependentMap.equal; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(50,4-50,9); use=FStar.DependentMap.fst(50,4-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.DependentMap.equal @u0 @x1 @x2 @x3 @x4))
     ;; def=FStar.DependentMap.fst(51,2-51,32); use=FStar.DependentMap.fst(51,2-51,32)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 @x1)
        ;; def=FStar.DependentMap.fst(51,12-51,32); use=FStar.DependentMap.fst(51,12-51,32)
        (= (FStar.DependentMap.sel @u0 @x1 @x2 @x3 @x5) (FStar.DependentMap.sel @u0 @x1 @x2 @x4 @x5)))
       :qid equation_FStar.DependentMap.equal.1)))
    :pattern ((FStar.DependentMap.equal @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.DependentMap.equal))
  :named equation_FStar.DependentMap.equal))
; interpretation_Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9
;;; Fact-ids: Name FStar.DependentMap.equal; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(51,2-51,32); use=FStar.DependentMap.fst(51,2-51,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.eq2
      @u2
      (ApplyTT @x3 @x0)
      (FStar.DependentMap.sel @u2 @x1 @x3 @x4 @x0)
      (FStar.DependentMap.sel @u2 @x1 @x3 @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9))
  :named interpretation_Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9))
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.DependentMap.equal; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(50,12-50,15); use=FStar.DependentMap.fst(50,63-51,10)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.DependentMap.equal; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(51,2-51,32); use=FStar.DependentMap.fst(51,2-51,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall U_zero @x0 (Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9 @x0 @u1 @x2 @x3 @x4)))
     ;; def=FStar.DependentMap.fst(51,2-51,32); use=FStar.DependentMap.fst(51,2-51,32)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 @x0)
        ;; def=FStar.DependentMap.fst(51,12-51,32); use=FStar.DependentMap.fst(51,12-51,32)
        (= (FStar.DependentMap.sel @u1 @x0 @x2 @x3 @x5) (FStar.DependentMap.sel @u1 @x0 @x2 @x4 @x5)))
       :qid l_quant_interp_799e814a1cd0eee1663bb8dd689241f0.1)))
    :pattern
     ((Valid
       (Prims.l_Forall U_zero @x0 (Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9 @x0 @u1 @x2 @x3 @x4))))
    :qid l_quant_interp_799e814a1cd0eee1663bb8dd689241f0))
  :named l_quant_interp_799e814a1cd0eee1663bb8dd689241f0))
; free var typing
;;; Fact-ids: Name FStar.DependentMap.equal; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(50,4-50,9); use=FStar.DependentMap.fst(50,4-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 (FStar.DependentMap.t @u0 @x1 @x2))
      (HasType @x4 (FStar.DependentMap.t @u0 @x1 @x2)))
     (HasType (FStar.DependentMap.equal @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.DependentMap.equal @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.DependentMap.equal))
  :named typing_FStar.DependentMap.equal))
; typing_Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9
;;; Fact-ids: Name FStar.DependentMap.equal; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(51,2-51,32); use=FStar.DependentMap.fst(51,2-51,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9))
  :named typing_Tm_abs_3918068fb04ee5455a7e2fb3c42a88a9))
(push) ;; push{1
; universe local constant
(declare-fun uu___122 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (key: Prims.eqtype)
;   (value: (_: key -> Type))
;   (m1: FStar.DependentMap.t key value)
;   (m2: FStar.DependentMap.t key value).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (k: key). FStar.DependentMap.sel m1 k == FStar.DependentMap.sel m2 k) /\
;     (forall (pure_result: Prims.unit). FStar.DependentMap.equal m1 m2 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let equal_intro’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___122))
       (HasType @x2 (FStar.DependentMap.t uu___122 @x0 @x1))
       (HasType @x3 (FStar.DependentMap.t uu___122 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.DependentMap.fsti(89,22-89,54); use=FStar.DependentMap.fst(53,82-53,84)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 @x0)
             ;; def=FStar.DependentMap.fsti(89,33-89,53); use=FStar.DependentMap.fst(53,82-53,84)
             (=
              (FStar.DependentMap.sel uu___122 @x0 @x1 @x2 @x5)
              (FStar.DependentMap.sel uu___122 @x0 @x1 @x3 @x5)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(53,82-53,84)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.DependentMap.fsti(90,15-90,28); use=FStar.DependentMap.fst(53,82-53,84)
              (or
               label_2
               ;; def=FStar.DependentMap.fsti(90,15-90,28); use=FStar.DependentMap.fst(53,82-53,84)
               (Valid
                ;; def=FStar.DependentMap.fsti(90,15-90,28); use=FStar.DependentMap.fst(53,82-53,84)
                (FStar.DependentMap.equal uu___122 @x0 @x1 @x2 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(53,82-53,84)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(53,82-53,84)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(53,82-53,84)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(53,82-53,84)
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

; QUERY ID: (FStar.DependentMap.equal_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.DependentMap.equal_intro
;;; Fact-ids: Name FStar.DependentMap.equal_intro; Namespace FStar.DependentMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 (FStar.DependentMap.t @u0 @x1 @x2))
      (HasType @x4 (FStar.DependentMap.t @u0 @x1 @x2))
      ;; def=FStar.DependentMap.fsti(89,22-89,54); use=FStar.DependentMap.fst(53,4-53,15)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         ;; def=FStar.DependentMap.fsti(89,33-89,53); use=FStar.DependentMap.fst(53,4-53,15)
         (=
          (FStar.DependentMap.sel @u0 @x1 @x2 @x3 @x5)
          (FStar.DependentMap.sel @u0 @x1 @x2 @x4 @x5)))
        :qid lemma_FStar.DependentMap.equal_intro.1)))
     ;; def=FStar.DependentMap.fsti(90,15-90,28); use=FStar.DependentMap.fst(53,4-53,15)
     (Valid
      ;; def=FStar.DependentMap.fsti(90,15-90,28); use=FStar.DependentMap.fst(53,4-53,15)
      (FStar.DependentMap.equal @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.DependentMap.equal @u0 @x1 @x2 @x3 @x4))
    :qid lemma_FStar.DependentMap.equal_intro))
  :named lemma_FStar.DependentMap.equal_intro))
(push) ;; push{1
; universe local constant
(declare-fun uu___73 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (key: Prims.eqtype) (value: (_: key -> Type)) (m: FStar.DependentMap.t key value).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.DependentMap.equal m m ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let equal_refl’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___73))
       (HasType @x2 (FStar.DependentMap.t uu___73 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(55,77-55,79)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.DependentMap.fsti(95,21-95,32); use=FStar.DependentMap.fst(55,77-55,79)
              (or
               label_2
               ;; def=FStar.DependentMap.fsti(95,21-95,32); use=FStar.DependentMap.fst(55,77-55,79)
               (Valid
                ;; def=FStar.DependentMap.fsti(95,21-95,32); use=FStar.DependentMap.fst(55,77-55,79)
                (FStar.DependentMap.equal uu___73 @x0 @x1 @x2 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(55,77-55,79)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(55,77-55,79)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(55,77-55,79)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(55,77-55,79)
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

; QUERY ID: (FStar.DependentMap.equal_refl, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.DependentMap.equal_refl
;;; Fact-ids: Name FStar.DependentMap.equal_refl; Namespace FStar.DependentMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 (FStar.DependentMap.t @u0 @x1 @x2)))
     ;; def=FStar.DependentMap.fsti(95,21-95,32); use=FStar.DependentMap.fst(55,4-55,14)
     (Valid
      ;; def=FStar.DependentMap.fsti(95,21-95,32); use=FStar.DependentMap.fst(55,4-55,14)
      (FStar.DependentMap.equal @u0 @x1 @x2 @x3 @x3)))
    :pattern ((FStar.DependentMap.equal @u0 @x1 @x2 @x3 @x3))
    :qid lemma_FStar.DependentMap.equal_refl))
  :named lemma_FStar.DependentMap.equal_refl))
(push) ;; push{1
; universe local constant
(declare-fun uu___93 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (key: Prims.eqtype)
;   (value: (_: key -> Type))
;   (m1: FStar.DependentMap.t key value)
;   (m2: FStar.DependentMap.t key value).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.DependentMap.equal m1 m2 /\ (forall (pure_result: Prims.unit). m1 == m2 ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (FStar.FunctionalExtensionality.feq m1.mappings m2.mappings <==>
;           FStar.FunctionalExtensionality.on_domain key m1.mappings ==
;           FStar.FunctionalExtensionality.on_domain key m2.mappings) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let equal_elim’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___93))
       (HasType @x2 (FStar.DependentMap.t uu___93 @x0 @x1))
       (HasType @x3 (FStar.DependentMap.t uu___93 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.DependentMap.fsti(100,22-100,35); use=FStar.DependentMap.fst(58,2-58,52)
          (Valid
           ;; def=FStar.DependentMap.fsti(100,22-100,35); use=FStar.DependentMap.fst(58,2-58,52)
           (FStar.DependentMap.equal uu___93 @x0 @x1 @x2 @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(58,2-58,52)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.DependentMap.fsti(100,46-100,56); use=FStar.DependentMap.fst(58,2-58,52)
              (or
               label_2
               ;; def=FStar.DependentMap.fsti(100,46-100,56); use=FStar.DependentMap.fst(58,2-58,52)
               (= @x2 @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(58,2-58,52)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(58,2-58,52)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(58,2-58,52)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(58,2-58,52)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(58,2-58,52)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=FStar.FunctionalExtensionality.fsti(133,21-133,72); use=FStar.DependentMap.fst(58,4-58,18)
             (iff
              ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.DependentMap.fst(58,4-58,18)
              (Valid
               ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.DependentMap.fst(58,4-58,18)
               (FStar.FunctionalExtensionality.feq
                U_zero
                uu___93
                @x0
                @x1
                (FStar.DependentMap.__proj__Mkt__item__mappings uu___93 @x0 @x1 @x2)
                (FStar.DependentMap.__proj__Mkt__item__mappings uu___93 @x0 @x1 @x3)))
              ;; def=FStar.FunctionalExtensionality.fsti(133,41-133,71); use=FStar.DependentMap.fst(58,4-58,18)
              (=
               (FStar.FunctionalExtensionality.on_domain
                U_zero
                uu___93
                @x0
                @x1
                (FStar.DependentMap.__proj__Mkt__item__mappings uu___93 @x0 @x1 @x2))
               (FStar.FunctionalExtensionality.on_domain
                U_zero
                uu___93
                @x0
                @x1
                (FStar.DependentMap.__proj__Mkt__item__mappings uu___93 @x0 @x1 @x3)))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(58,2-58,52)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(58,2-58,52)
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

; QUERY ID: (FStar.DependentMap.equal_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___57 () Universe)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (key: Prims.eqtype)
;   (value: (_: key -> Type))
;   (p: (_: key -> Prims.prop))
;   (m: FStar.DependentMap.t key value).
;   (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *) Prims.hasEq key
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.DependentMap.restrict’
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
   ;; def=FStar.DependentMap.fsti(105,0-106,33); use=FStar.DependentMap.fsti(105,0-106,33)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___57))
       (HasType @x2 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
       (HasType @x3 (FStar.DependentMap.t uu___57 @x0 @x1)))
      ;; def=FStar.DependentMap.fsti(105,15-105,18); use=FStar.DependentMap.fsti(106,17-106,20)
      (or
       label_1
       ;; def=FStar.DependentMap.fsti(105,15-105,18); use=FStar.DependentMap.fsti(106,17-106,20)
       (Valid
        ;; def=FStar.DependentMap.fsti(105,15-105,18); use=FStar.DependentMap.fsti(106,17-106,20)
        (Prims.hasEq U_zero @x0))))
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

; QUERY ID: (FStar.DependentMap.restrict, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___57 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(61,27-61,40); use=FStar.DependentMap.fst(61,27-61,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named refinement_kinding_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(61,27-61,40); use=FStar.DependentMap.fst(61,27-61,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.DependentMap.fst(61,35-61,38); use=FStar.DependentMap.fst(61,35-61,38)
      (Valid
       ;; def=FStar.DependentMap.fst(61,35-61,38); use=FStar.DependentMap.fst(61,35-61,38)
       (ApplyTT @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named refinement_interpretation_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
; haseq for Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(61,27-61,40); use=FStar.DependentMap.fst(61,27-61,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x1)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1))))
    :qid haseqTm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named haseqTm_refine_58c34dee72b3fe507ef917efaa9a3ebf))


; Encoding query formula : forall (key: Prims.eqtype)
;   (value: (_: key -> Type))
;   (p: (_: key -> Prims.prop))
;   (m: FStar.DependentMap.t key value).
;   (* - Could not prove post-condition *)
;   Prims.hasEq key /\
;   (forall (any_result: Type0).
;       k: key{p k} == any_result ==>
;       FStar.FunctionalExtensionality.is_restricted (k: key{p k})
;         (FStar.FunctionalExtensionality.on_domain (k: key{p k}) m.mappings))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let restrict’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___57))
       (HasType @x2 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
       (HasType @x3 (FStar.DependentMap.t uu___57 @x0 @x1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.DependentMap.fst(61,4-61,51)
      (and
       ;; def=FStar.DependentMap.fst(60,15-60,18); use=FStar.DependentMap.fst(61,31-61,34)
       (or
        label_1
        ;; def=FStar.DependentMap.fst(60,15-60,18); use=FStar.DependentMap.fst(61,31-61,34)
        (Valid
         ;; def=FStar.DependentMap.fst(60,15-60,18); use=FStar.DependentMap.fst(61,31-61,34)
         (Prims.hasEq U_zero @x0)))
       ;; def=Prims.fst(419,66-419,102); use=FStar.DependentMap.fst(61,4-61,51)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Tm_type U_zero))
           ;; def=FStar.DependentMap.fst(21,8-61,40); use=FStar.DependentMap.fst(61,4-61,51)
           (= (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x0) @x4))
          ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(61,15-61,51)
          (or
           label_2
           ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(61,15-61,51)
           (Valid
            ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(61,15-61,51)
            (FStar.FunctionalExtensionality.is_restricted
             U_zero
             uu___57
             (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x0)
             @x1
             (FStar.FunctionalExtensionality.on_domain
              U_zero
              uu___57
              (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x0)
              @x1
              (FStar.DependentMap.__proj__Mkt__item__mappings uu___57 @x0 @x1 @x3))))))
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

; QUERY ID: (FStar.DependentMap.restrict, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf (Term Term) Term)
; haseq for Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf
;;; Fact-ids: Name FStar.DependentMap.restrict; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(106,13-106,26); use=FStar.DependentMap.fst(60,4-60,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x1)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1))))
    :qid haseqTm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named haseqTm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
; refinement_interpretation
;;; Fact-ids: Name FStar.DependentMap.restrict; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(106,13-106,26); use=FStar.DependentMap.fst(60,4-60,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.DependentMap.fsti(106,21-106,24); use=FStar.DependentMap.fst(60,4-60,12)
      (Valid
       ;; def=FStar.DependentMap.fsti(106,21-106,24); use=FStar.DependentMap.fst(60,4-60,12)
       (ApplyTT @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named refinement_interpretation_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
; refinement kinding
;;; Fact-ids: Name FStar.DependentMap.restrict; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(106,13-106,26); use=FStar.DependentMap.fst(60,4-60,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
  :named refinement_kinding_Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf))
(push) ;; push{1
; universe local constant
(declare-fun uu___112 () Universe)
(declare-fun label_1 () Bool)



(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fsti(115,6-115,55); use=FStar.DependentMap.fsti(115,6-115,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; Encoding query formula : forall (key: Prims.eqtype)
;   (value: (_: key -> Type))
;   (p: (_: key -> Prims.prop))
;   (m: FStar.DependentMap.t key value)
;   (k: key{p k})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) Prims.hasEq key
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.DependentMap.sel_restrict’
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
   ;; def=FStar.DependentMap.fsti(109,0-115,55); use=FStar.DependentMap.fsti(109,0-115,55)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___112))
       (HasType @x2 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
       (HasType @x3 (FStar.DependentMap.t uu___112 @x0 @x1))
       (HasType @x4 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x0))
       (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=FStar.DependentMap.fsti(110,8-110,11); use=FStar.DependentMap.fsti(115,27-115,35)
      (or
       label_1
       ;; def=FStar.DependentMap.fsti(110,8-110,11); use=FStar.DependentMap.fsti(115,21-115,54)
       (Valid
        ;; def=FStar.DependentMap.fsti(110,8-110,11); use=FStar.DependentMap.fsti(115,21-115,54)
        (Prims.hasEq U_zero @x0))))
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

; QUERY ID: (FStar.DependentMap.sel_restrict, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.DependentMap.restrict (Universe Term Term Term Term) Term)
; Equation for FStar.DependentMap.restrict
;;; Fact-ids: Name FStar.DependentMap.restrict; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(60,4-60,12); use=FStar.DependentMap.fst(60,4-60,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.DependentMap.restrict @u0 @x1 @x2 @x3 @x4)
     (FStar.DependentMap.Mkt
      @u0
      (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x3 @x1)
      @x2
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u0
       (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x3 @x1)
       @x2
       (FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x4))))
    :pattern ((FStar.DependentMap.restrict @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.DependentMap.restrict))
  :named equation_FStar.DependentMap.restrict))
; free var typing
;;; Fact-ids: Name FStar.DependentMap.restrict; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(60,4-60,12); use=FStar.DependentMap.fst(60,4-60,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1))
      (HasType @x4 (FStar.DependentMap.t @u0 @x1 @x2)))
     (HasType
      (FStar.DependentMap.restrict @u0 @x1 @x2 @x3 @x4)
      (FStar.DependentMap.t @u0 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x3 @x1) @x2)))
    :pattern ((FStar.DependentMap.restrict @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.DependentMap.restrict))
  :named typing_FStar.DependentMap.restrict))
(push) ;; push{1
; universe local constant
(declare-fun uu___112 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (key: Prims.eqtype)
;   (value: (_: key -> Type))
;   (p: (_: key -> Prims.prop))
;   (m: FStar.DependentMap.t key value)
;   (k: key{p k}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.DependentMap.sel (FStar.DependentMap.restrict p m) k == FStar.DependentMap.sel m k ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_restrict’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___112))
       (HasType @x2 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
       (HasType @x3 (FStar.DependentMap.t uu___112 @x0 @x1))
       (HasType @x4 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(69,7-69,9)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.DependentMap.fsti(115,21-115,54); use=FStar.DependentMap.fst(69,7-69,9)
              (or
               label_2
               ;; def=FStar.DependentMap.fsti(115,21-115,54); use=FStar.DependentMap.fst(69,7-69,9)
               (=
                (FStar.DependentMap.sel
                 uu___112
                 (Tm_refine_58c34dee72b3fe507ef917efaa9a3ebf @x2 @x0)
                 @x1
                 (FStar.DependentMap.restrict uu___112 @x0 @x1 @x2 @x3)
                 @x4)
                (FStar.DependentMap.sel uu___112 @x0 @x1 @x3 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(69,7-69,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(69,7-69,9)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(69,7-69,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(69,7-69,9)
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

; QUERY ID: (FStar.DependentMap.sel_restrict, 2)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___102 () Universe)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (key1: Prims.eqtype)
;   (value1: (_: key1 -> Type))
;   (key2: Prims.eqtype)
;   (value2: (_: key2 -> Type))
;   (k: FStar.Pervasives.either key1 key2).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post Type).
;     (forall (x: Type). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Inl? k) /\ ~(Inr? k) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let concat_value’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___102))
       (HasType @x2 Prims.eqtype)
       (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 uu___102))
       (HasType @x4 (FStar.Pervasives.either U_zero U_zero @x0 @x2)))
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post (U_succ uu___102) (Tm_type uu___102)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.DependentMap.fsti(134,2-136,23)
          (forall ((@x6 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.DependentMap.fsti(134,2-136,23)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.DependentMap.fsti(134,2-136,23)
             (ApplyTT @x5 @x6))
            :pattern ((ApplyTT @x5 @x6))
            :qid @query.2))
          ;; def=FStar.DependentMap.fsti(132,7-132,8); use=FStar.DependentMap.fsti(134,8-134,9)
          (not
           ;; def=FStar.DependentMap.fsti(132,7-132,8); use=FStar.DependentMap.fsti(134,8-134,9)
           (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl U_zero U_zero @x0 @x2 @x4)))
          ;; def=FStar.DependentMap.fsti(132,7-132,8); use=FStar.DependentMap.fsti(134,8-134,9)
          (not
           ;; def=FStar.DependentMap.fsti(132,7-132,8); use=FStar.DependentMap.fsti(134,8-134,9)
           (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inr U_zero U_zero @x0 @x2 @x4))))
         label_1)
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

; QUERY ID: (FStar.DependentMap.concat_value, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.DependentMap.concat_value (Universe Term Term Term Term Term) Term)
; Equation for FStar.DependentMap.concat_value
;;; Fact-ids: Name FStar.DependentMap.concat_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(127,4-127,16); use=FStar.DependentMap.fsti(127,4-127,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5)
     (let ((@lb6 @x5))
      (ite
       (is-FStar.Pervasives.Inl @lb6)
       (ApplyTT @x2 (FStar.Pervasives.Inl_@v @lb6))
       (ite (is-FStar.Pervasives.Inr @lb6) (ApplyTT @x4 (FStar.Pervasives.Inr_@v @lb6)) Tm_unit))))
    :pattern ((FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.DependentMap.concat_value))
  :named equation_FStar.DependentMap.concat_value))
; free var typing
;;; Fact-ids: Name FStar.DependentMap.concat_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(127,4-127,16); use=FStar.DependentMap.fsti(127,4-127,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 Prims.eqtype)
      (HasType @x4 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x3 @u0))
      (HasType @x5 (FStar.Pervasives.either U_zero U_zero @x1 @x3)))
     (HasType (FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :pattern ((FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.DependentMap.concat_value))
  :named typing_FStar.DependentMap.concat_value))
(push) ;; push{1
; universe local constant
(declare-fun uu___181 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (key1: Prims.eqtype)
;   (value1: (_: key1 -> Type))
;   (key2: Prims.eqtype)
;   (value2: (_: key2 -> Type))
;   (m1: (k1: key1 -> value1 k1))
;   (m2: (k2: key2 -> value2 k2))
;   (k: FStar.Pervasives.either key1 key2).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.DependentMap.concat_value value1 value2 k)).
;     (forall (x: FStar.DependentMap.concat_value value1 value2 k). {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (~(Inl? k) /\ ~(Inr? k) ==> Prims.l_False) /\
;     (forall (b: key1).
;         k == FStar.Pervasives.Inl b ==>
;         Prims.has_type (m1 b) (FStar.DependentMap.concat_value value1 value2 k)) /\
;     (~(Inl? k) ==>
;       (forall (b: key2).
;           k == FStar.Pervasives.Inr b ==>
;           Prims.has_type (m2 b) (FStar.DependentMap.concat_value value1 value2 k)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let concat_mappings’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___181))
       (HasType @x2 Prims.eqtype)
       (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 uu___181))
       (HasType @x4 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x0 @x1 uu___181))
       (HasType @x5 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x2 @x3 uu___181))
       (HasType @x6 (FStar.Pervasives.either U_zero U_zero @x0 @x2)))
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType
           @x7
           (Prims.pure_post uu___181 (FStar.DependentMap.concat_value uu___181 @x0 @x1 @x2 @x3 @x6)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.DependentMap.fst(80,2-82,19)
          (forall ((@x8 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.DependentMap.fst(80,2-82,19)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.DependentMap.fst(80,2-82,19)
             (ApplyTT @x7 @x8))
            :pattern ((ApplyTT @x7 @x8))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.DependentMap.fst(80,2-82,19)
         (and
          (implies
           ;; def=FStar.DependentMap.fst(78,7-78,8); use=FStar.DependentMap.fst(80,8-80,9)
           (and
            ;; def=FStar.DependentMap.fst(78,7-78,8); use=FStar.DependentMap.fst(80,8-80,9)
            (not
             ;; def=FStar.DependentMap.fst(78,7-78,8); use=FStar.DependentMap.fst(80,8-80,9)
             (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl U_zero U_zero @x0 @x2 @x6)))
            ;; def=FStar.DependentMap.fst(78,7-78,8); use=FStar.DependentMap.fst(80,8-80,9)
            (not
             ;; def=FStar.DependentMap.fst(78,7-78,8); use=FStar.DependentMap.fst(80,8-80,9)
             (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inr U_zero U_zero @x0 @x2 @x6))))
           label_1)
          ;; def=Prims.fst(381,28-381,49); use=FStar.DependentMap.fst(80,2-82,19)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 @x0)
              ;; def=FStar.DependentMap.fst(78,7-81,10); use=FStar.DependentMap.fst(80,8-81,10)
              (= @x6 (FStar.Pervasives.Inl U_zero U_zero @x0 @x2 @x8)))
             ;; def=FStar.DependentMap.fst(81,14-81,19); use=FStar.DependentMap.fst(81,14-81,19)
             (or
              label_2
              (HasType
               (ApplyTT @x4 @x8)
               (FStar.DependentMap.concat_value uu___181 @x0 @x1 @x2 @x3 @x6))))
            :qid @query.3))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.DependentMap.fst(80,2-82,19)
           (not
            ;; def=FStar.DependentMap.fst(78,7-78,8); use=FStar.DependentMap.fst(80,8-80,9)
            (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl U_zero U_zero @x0 @x2 @x6)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.DependentMap.fst(80,2-82,19)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 @x2)
               ;; def=FStar.DependentMap.fst(78,7-82,10); use=FStar.DependentMap.fst(80,8-82,10)
               (= @x6 (FStar.Pervasives.Inr U_zero U_zero @x0 @x2 @x8)))
              ;; def=FStar.DependentMap.fst(82,14-82,19); use=FStar.DependentMap.fst(82,14-82,19)
              (or
               label_3
               (HasType
                (ApplyTT @x5 @x8)
                (FStar.DependentMap.concat_value uu___181 @x0 @x1 @x2 @x3 @x6))))
             :qid @query.4)))))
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

; QUERY ID: (FStar.DependentMap.concat_mappings, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun v () Universe)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (key1: Prims.eqtype)
;   (value1: (_: key1 -> Type))
;   (key2: Prims.eqtype)
;   (value2: (_: key2 -> Type))
;   (m1: FStar.DependentMap.t key1 value1)
;   (m2: FStar.DependentMap.t key2 value2).
;   (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;   Prims.hasEq (FStar.Pervasives.either key1 key2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.DependentMap.concat’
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
   ;; def=FStar.DependentMap.fsti(139,0-146,61); use=FStar.DependentMap.fsti(139,0-146,61)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 v))
       (HasType @x2 Prims.eqtype)
       (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 v))
       (HasType @x4 (FStar.DependentMap.t v @x0 @x1))
       (HasType @x5 (FStar.DependentMap.t v @x2 @x3)))
      ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fsti(146,13-146,31)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fsti(146,13-146,31)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fsti(146,13-146,31)
        (Prims.hasEq U_zero (FStar.Pervasives.either U_zero U_zero @x0 @x2)))))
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

; QUERY ID: (FStar.DependentMap.concat, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.DependentMap.concat_mappings (Universe Term Term Term Term Term Term Term) Term)
(declare-fun FStar.DependentMap.concat_mappings@tok (Universe) Term)
(declare-fun FStar.DependentMap.concat_value@tok (Universe) Term)
; m1: (k1: key1 -> value1 k1) -> m2: (k2: key2 -> value2 k2) -> k: either key1 key2   -> concat_value value1 value2 k
(declare-fun Tm_arrow_028667c8a9b9628fa84e83215425426c (Universe) Term)
; value1: (_: key1 -> Type) -> value2: (_: key2 -> Type) -> k: either key1 key2 -> Type
(declare-fun Tm_arrow_19355e71201f91dc4c9ee303060fec9e (Universe) Term)
; interpretation_Tm_arrow_028667c8a9b9628fa84e83215425426c
;;; Fact-ids: Name FStar.DependentMap.concat_mappings; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(72,8-79,34); use=FStar.DependentMap.fst(72,14-79,34)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_028667c8a9b9628fa84e83215425426c @u1))
     (and
      ;; def=FStar.DependentMap.fst(72,8-79,34); use=FStar.DependentMap.fst(72,14-79,34)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
          (HasType @x4 Prims.eqtype)
          (HasType @x5 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x4 @u1))
          (HasType @x6 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x2 @x3 @u1))
          (HasType @x7 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x4 @x5 @u1))
          (HasType @x8 (FStar.Pervasives.either U_zero U_zero @x2 @x4)))
         (HasType
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
           @x8)
          (FStar.DependentMap.concat_value @u1 @x2 @x3 @x4 @x5 @x8)))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
           @x8))
        :qid FStar.DependentMap_interpretation_Tm_arrow_028667c8a9b9628fa84e83215425426c.1))
      (IsTotFun @x0)
      ;; def=FStar.DependentMap.fst(72,8-79,34); use=FStar.DependentMap.fst(72,14-79,34)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.DependentMap_interpretation_Tm_arrow_028667c8a9b9628fa84e83215425426c.2))
      ;; def=FStar.DependentMap.fst(72,8-79,34); use=FStar.DependentMap.fst(72,14-79,34)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.DependentMap_interpretation_Tm_arrow_028667c8a9b9628fa84e83215425426c.3))
      ;; def=FStar.DependentMap.fst(72,8-79,34); use=FStar.DependentMap.fst(72,14-79,34)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
          (HasType @x4 Prims.eqtype))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.DependentMap_interpretation_Tm_arrow_028667c8a9b9628fa84e83215425426c.4))
      ;; def=FStar.DependentMap.fst(72,8-79,34); use=FStar.DependentMap.fst(72,14-79,34)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
          (HasType @x4 Prims.eqtype)
          (HasType @x5 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x4 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.DependentMap_interpretation_Tm_arrow_028667c8a9b9628fa84e83215425426c.5))
      ;; def=FStar.DependentMap.fst(72,8-79,34); use=FStar.DependentMap.fst(72,14-79,34)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
          (HasType @x4 Prims.eqtype)
          (HasType @x5 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x4 @u1))
          (HasType @x6 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x2 @x3 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid FStar.DependentMap_interpretation_Tm_arrow_028667c8a9b9628fa84e83215425426c.6))
      ;; def=FStar.DependentMap.fst(72,8-79,34); use=FStar.DependentMap.fst(72,14-79,34)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
          (HasType @x4 Prims.eqtype)
          (HasType @x5 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x4 @u1))
          (HasType @x6 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x2 @x3 @u1))
          (HasType @x7 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x4 @x5 @u1)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7))
        :qid FStar.DependentMap_interpretation_Tm_arrow_028667c8a9b9628fa84e83215425426c.7))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_028667c8a9b9628fa84e83215425426c @u1)))
    :qid FStar.DependentMap_interpretation_Tm_arrow_028667c8a9b9628fa84e83215425426c))
  :named FStar.DependentMap_interpretation_Tm_arrow_028667c8a9b9628fa84e83215425426c))
; interpretation_Tm_arrow_19355e71201f91dc4c9ee303060fec9e
;;; Fact-ids: Name FStar.DependentMap.concat_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(128,8-133,14); use=FStar.DependentMap.fsti(128,14-133,14)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_19355e71201f91dc4c9ee303060fec9e @u1))
     (and
      ;; def=FStar.DependentMap.fsti(128,8-133,14); use=FStar.DependentMap.fsti(128,14-133,14)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
          (HasType @x4 Prims.eqtype)
          (HasType @x5 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x4 @u1))
          (HasType @x6 (FStar.Pervasives.either U_zero U_zero @x2 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)
          (Tm_type @u1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid FStar.DependentMap_interpretation_Tm_arrow_19355e71201f91dc4c9ee303060fec9e.1))
      (IsTotFun @x0)
      ;; def=FStar.DependentMap.fsti(128,8-133,14); use=FStar.DependentMap.fsti(128,14-133,14)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.DependentMap_interpretation_Tm_arrow_19355e71201f91dc4c9ee303060fec9e.2))
      ;; def=FStar.DependentMap.fsti(128,8-133,14); use=FStar.DependentMap.fsti(128,14-133,14)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.DependentMap_interpretation_Tm_arrow_19355e71201f91dc4c9ee303060fec9e.3))
      ;; def=FStar.DependentMap.fsti(128,8-133,14); use=FStar.DependentMap.fsti(128,14-133,14)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
          (HasType @x4 Prims.eqtype))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.DependentMap_interpretation_Tm_arrow_19355e71201f91dc4c9ee303060fec9e.4))
      ;; def=FStar.DependentMap.fsti(128,8-133,14); use=FStar.DependentMap.fsti(128,14-133,14)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
          (HasType @x4 Prims.eqtype)
          (HasType @x5 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x4 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.DependentMap_interpretation_Tm_arrow_19355e71201f91dc4c9ee303060fec9e.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_19355e71201f91dc4c9ee303060fec9e @u1)))
    :qid FStar.DependentMap_interpretation_Tm_arrow_19355e71201f91dc4c9ee303060fec9e))
  :named FStar.DependentMap_interpretation_Tm_arrow_19355e71201f91dc4c9ee303060fec9e))
; Equation for FStar.DependentMap.concat_mappings
;;; Fact-ids: Name FStar.DependentMap.concat_mappings; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(71,4-71,19); use=FStar.DependentMap.fst(71,4-71,19)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.DependentMap.concat_mappings @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (let ((@lb8 @x7))
      (ite
       (is-FStar.Pervasives.Inl @lb8)
       (ApplyTT @x5 (FStar.Pervasives.Inl_@v @lb8))
       (ite (is-FStar.Pervasives.Inr @lb8) (ApplyTT @x6 (FStar.Pervasives.Inr_@v @lb8)) Tm_unit))))
    :pattern ((FStar.DependentMap.concat_mappings @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_FStar.DependentMap.concat_mappings))
  :named equation_FStar.DependentMap.concat_mappings))
; function token typing
;;; Fact-ids: Name FStar.DependentMap.concat_mappings; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(71,4-71,19); use=FStar.DependentMap.fst(71,4-71,19)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.DependentMap.concat_mappings@tok @u0)
     (Tm_arrow_028667c8a9b9628fa84e83215425426c @u0))
    :pattern ((FStar.DependentMap.concat_mappings@tok @u0))
    :qid function_token_typing_FStar.DependentMap.concat_mappings))
  :named function_token_typing_FStar.DependentMap.concat_mappings))
; function token typing
;;; Fact-ids: Name FStar.DependentMap.concat_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(127,4-127,16); use=FStar.DependentMap.fsti(127,4-127,16)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.DependentMap.concat_value@tok @u0)
     (Tm_arrow_19355e71201f91dc4c9ee303060fec9e @u0))
    :pattern ((FStar.DependentMap.concat_value@tok @u0))
    :qid function_token_typing_FStar.DependentMap.concat_value))
  :named function_token_typing_FStar.DependentMap.concat_value))
; kinding_Tm_arrow_028667c8a9b9628fa84e83215425426c
;;; Fact-ids: Name FStar.DependentMap.concat_mappings; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(72,8-79,34); use=FStar.DependentMap.fst(72,14-79,34)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_028667c8a9b9628fa84e83215425426c @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_028667c8a9b9628fa84e83215425426c @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_028667c8a9b9628fa84e83215425426c))
  :named kinding_Tm_arrow_028667c8a9b9628fa84e83215425426c))
; kinding_Tm_arrow_19355e71201f91dc4c9ee303060fec9e
;;; Fact-ids: Name FStar.DependentMap.concat_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(128,8-133,14); use=FStar.DependentMap.fsti(128,14-133,14)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_19355e71201f91dc4c9ee303060fec9e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_19355e71201f91dc4c9ee303060fec9e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_19355e71201f91dc4c9ee303060fec9e))
  :named kinding_Tm_arrow_19355e71201f91dc4c9ee303060fec9e))
; Name-token correspondence
;;; Fact-ids: Name FStar.DependentMap.concat_mappings; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(71,4-71,19); use=FStar.DependentMap.fst(71,4-71,19)
  (forall ((@u0 Universe))
   (! ;; def=FStar.DependentMap.fst(71,4-71,19); use=FStar.DependentMap.fst(71,4-71,19)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_mappings@tok @u0) @x1) @x2) @x3)
           @x4)
          @x5)
         @x6)
        @x7)
       (FStar.DependentMap.concat_mappings @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_mappings@tok @u0) @x1) @x2) @x3)
            @x4)
           @x5)
          @x6)
         @x7))
      :pattern ((FStar.DependentMap.concat_mappings @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
      :qid token_correspondence_FStar.DependentMap.concat_mappings.1))
    :pattern ((FStar.DependentMap.concat_mappings@tok @u0))
    :qid token_correspondence_FStar.DependentMap.concat_mappings))
  :named token_correspondence_FStar.DependentMap.concat_mappings))
; Name-token correspondence
;;; Fact-ids: Name FStar.DependentMap.concat_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(127,4-127,16); use=FStar.DependentMap.fsti(127,4-127,16)
  (forall ((@u0 Universe))
   (! ;; def=FStar.DependentMap.fsti(127,4-127,16); use=FStar.DependentMap.fsti(127,4-127,16)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_value@tok @u0) @x1) @x2) @x3)
         @x4)
        @x5)
       (FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_value@tok @u0) @x1) @x2) @x3)
          @x4)
         @x5))
      :pattern ((FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.DependentMap.concat_value.1))
    :pattern ((FStar.DependentMap.concat_value@tok @u0))
    :qid token_correspondence_FStar.DependentMap.concat_value))
  :named token_correspondence_FStar.DependentMap.concat_value))
; free var typing
;;; Fact-ids: Name FStar.DependentMap.concat_mappings; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(71,4-71,19); use=FStar.DependentMap.fst(71,4-71,19)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 Prims.eqtype)
      (HasType @x4 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x3 @u0))
      (HasType @x5 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x1 @x2 @u0))
      (HasType @x6 (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x3 @x4 @u0))
      (HasType @x7 (FStar.Pervasives.either U_zero U_zero @x1 @x3)))
     (HasType
      (FStar.DependentMap.concat_mappings @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
      (FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x7)))
    :pattern ((FStar.DependentMap.concat_mappings @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.DependentMap.concat_mappings))
  :named typing_FStar.DependentMap.concat_mappings))
(push) ;; push{1
; universe local constant
(declare-fun v () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_value@tok @u0) @x1) @x2) @x3)
       @x4)
      @x5))
    :pattern ((FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_cfea438dc89cb7a9341e49ea6c14d3dd))
  :named @kick_partial_app_cfea438dc89cb7a9341e49ea6c14d3dd))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.DependentMap.concat_mappings @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_mappings@tok @u0) @x1) @x2) @x3)
         @x4)
        @x5)
       @x6)
      @x7))
    :pattern ((FStar.DependentMap.concat_mappings @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_218d405e3261548ed53ece677e2a469f))
  :named @kick_partial_app_218d405e3261548ed53ece677e2a469f))
; Encoding query formula : forall (key1: Prims.eqtype)
;   (value1: (_: key1 -> Type))
;   (key2: Prims.eqtype)
;   (value2: (_: key2 -> Type))
;   (m1: FStar.DependentMap.t key1 value1)
;   (m2: FStar.DependentMap.t key2 value2).
;   Prims.hasEq (FStar.Pervasives.either key1 key2) /\
;   Prims.hasEq (FStar.Pervasives.either key1 key2) /\
;   (forall (return_val: Prims.eqtype).
;       return_val == FStar.Pervasives.either key1 key2 ==>
;       FStar.FunctionalExtensionality.is_restricted (FStar.Pervasives.either key1 key2)
;         (FStar.FunctionalExtensionality.on_domain (FStar.Pervasives.either key1 key2)
;             (FStar.DependentMap.concat_mappings m1.mappings m2.mappings)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let concat’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 v))
       (HasType @x2 Prims.eqtype)
       (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 v))
       (HasType @x4 (FStar.DependentMap.t v @x0 @x1))
       (HasType @x5 (FStar.DependentMap.t v @x2 @x3)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.DependentMap.fst(91,13-92,87)
      (and
       ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fst(91,13-91,31)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fst(92,4-92,87)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fst(92,4-92,87)
         (Prims.hasEq U_zero (FStar.Pervasives.either U_zero U_zero @x0 @x2))))
       ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fst(92,27-92,45)
       (or
        label_2
        ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fst(92,27-92,45)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fst(92,27-92,45)
         (Prims.hasEq U_zero (FStar.Pervasives.either U_zero U_zero @x0 @x2))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.DependentMap.fst(92,4-92,87)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.eqtype)
           ;; def=Prims.fst(322,26-322,41); use=FStar.DependentMap.fst(92,4-92,87)
           (= @x6 (FStar.Pervasives.either U_zero U_zero @x0 @x2)))
          ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(92,15-92,87)
          (or
           label_3
           ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(92,15-92,87)
           (Valid
            ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(92,15-92,87)
            (FStar.FunctionalExtensionality.is_restricted
             U_zero
             v
             (FStar.Pervasives.either U_zero U_zero @x0 @x2)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_value@tok v) @x0) @x1) @x2)
              @x3)
             (FStar.FunctionalExtensionality.on_domain
              U_zero
              v
              (FStar.Pervasives.either U_zero U_zero @x0 @x2)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_value@tok v) @x0) @x1) @x2)
               @x3)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_mappings@tok v) @x0) @x1) @x2)
                 @x3)
                (FStar.DependentMap.__proj__Mkt__item__mappings v @x0 @x1 @x4))
               (FStar.DependentMap.__proj__Mkt__item__mappings v @x2 @x3 @x5)))))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.DependentMap.concat, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun v () Universe)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fsti(158,6-158,64); use=FStar.DependentMap.fsti(158,6-158,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; Encoding query formula : forall (key1: Prims.eqtype)
;   (value1: (_: key1 -> Type))
;   (key2: Prims.eqtype)
;   (value2: (_: key2 -> Type))
;   (m1: FStar.DependentMap.t key1 value1)
;   (m2: FStar.DependentMap.t key2 value2)
;   (k1: key1)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) Prims.hasEq (FStar.Pervasives.either key1 key2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.DependentMap.sel_concat_l’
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
   ;; def=FStar.DependentMap.fsti(150,0-158,64); use=FStar.DependentMap.fsti(150,0-158,64)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 v))
       (HasType @x2 Prims.eqtype)
       (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 v))
       (HasType @x4 (FStar.DependentMap.t v @x0 @x1))
       (HasType @x5 (FStar.DependentMap.t v @x2 @x3))
       (HasType @x6 @x0)
       (HasType @x7 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fsti(158,27-158,33)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fsti(158,27-158,33)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fsti(158,27-158,33)
        (Prims.hasEq U_zero (FStar.Pervasives.either U_zero U_zero @x0 @x2)))))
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

; QUERY ID: (FStar.DependentMap.sel_concat_l, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.DependentMap.concat (Universe Term Term Term Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.DependentMap.concat; Namespace FStar.DependentMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_value@tok @u0) @x1) @x2) @x3)
       @x4)
      @x5))
    :pattern ((FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_556ea668a16e4e8e60ab8ca29ffc1fcb))
  :named @kick_partial_app_556ea668a16e4e8e60ab8ca29ffc1fcb))
; kick_partial_app
;;; Fact-ids: Name FStar.DependentMap.concat; Namespace FStar.DependentMap
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.DependentMap.concat_mappings @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_mappings@tok @u0) @x1) @x2) @x3)
         @x4)
        @x5)
       @x6)
      @x7))
    :pattern ((FStar.DependentMap.concat_mappings @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_c6b9a24bc914bce39ef00ba09b427ff4))
  :named @kick_partial_app_c6b9a24bc914bce39ef00ba09b427ff4))
; Equation for FStar.DependentMap.concat
;;; Fact-ids: Name FStar.DependentMap.concat; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(84,4-84,10); use=FStar.DependentMap.fst(84,4-84,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.DependentMap.concat @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (FStar.DependentMap.Mkt
      @u0
      (FStar.Pervasives.either U_zero U_zero @x1 @x3)
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_value@tok @u0) @x1) @x2) @x3)
       @x4)
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u0
       (FStar.Pervasives.either U_zero U_zero @x1 @x3)
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_value@tok @u0) @x1) @x2) @x3)
        @x4)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_mappings@tok @u0) @x1) @x2) @x3)
          @x4)
         (FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x5))
        (FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x3 @x4 @x6)))))
    :pattern ((FStar.DependentMap.concat @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_FStar.DependentMap.concat))
  :named equation_FStar.DependentMap.concat))
; free var typing
;;; Fact-ids: Name FStar.DependentMap.concat; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(84,4-84,10); use=FStar.DependentMap.fst(84,4-84,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 Prims.eqtype)
      (HasType @x4 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x3 @u0))
      (HasType @x5 (FStar.DependentMap.t @u0 @x1 @x2))
      (HasType @x6 (FStar.DependentMap.t @u0 @x3 @x4)))
     (HasType
      (FStar.DependentMap.concat @u0 @x1 @x2 @x3 @x4 @x5 @x6)
      (FStar.DependentMap.t
       @u0
       (FStar.Pervasives.either U_zero U_zero @x1 @x3)
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_value@tok @u0) @x1) @x2) @x3)
        @x4))))
    :pattern ((FStar.DependentMap.concat @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.DependentMap.concat))
  :named typing_FStar.DependentMap.concat))
(push) ;; push{1
; universe local constant
(declare-fun v () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_value@tok @u0) @x1) @x2) @x3)
       @x4)
      @x5))
    :pattern ((FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_cfea438dc89cb7a9341e49ea6c14d3dd))
  :named @kick_partial_app_cfea438dc89cb7a9341e49ea6c14d3dd))
; Encoding query formula : forall (key1: Prims.eqtype)
;   (value1: (_: key1 -> Type))
;   (key2: Prims.eqtype)
;   (value2: (_: key2 -> Type))
;   (m1: FStar.DependentMap.t key1 value1)
;   (m2: FStar.DependentMap.t key2 value2)
;   (k1: key1).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.DependentMap.sel (FStar.DependentMap.concat m1 m2) (FStar.Pervasives.Inl k1) ==
;         FStar.DependentMap.sel m1 k1 ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_concat_l’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 v))
       (HasType @x2 Prims.eqtype)
       (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 v))
       (HasType @x4 (FStar.DependentMap.t v @x0 @x1))
       (HasType @x5 (FStar.DependentMap.t v @x2 @x3))
       (HasType @x6 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(102,7-102,9)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=FStar.DependentMap.fsti(158,21-158,63); use=FStar.DependentMap.fst(102,7-102,9)
              (or
               label_2
               ;; def=FStar.DependentMap.fsti(158,21-158,63); use=FStar.DependentMap.fst(102,7-102,9)
               (=
                (FStar.DependentMap.sel
                 v
                 (FStar.Pervasives.either U_zero U_zero @x0 @x2)
                 (ApplyTT
                  (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_value@tok v) @x0) @x1) @x2)
                  @x3)
                 (FStar.DependentMap.concat v @x0 @x1 @x2 @x3 @x4 @x5)
                 (FStar.Pervasives.Inl U_zero U_zero @x0 @x2 @x6))
                (FStar.DependentMap.sel v @x0 @x1 @x4 @x6))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(102,7-102,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(102,7-102,9)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(102,7-102,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(102,7-102,9)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x7 @x8)))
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

; QUERY ID: (FStar.DependentMap.sel_concat_l, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___132 () Universe)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fsti(170,6-170,64); use=FStar.DependentMap.fsti(170,6-170,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; Encoding query formula : forall (key1: Prims.eqtype)
;   (value1: (_: key1 -> Type))
;   (key2: Prims.eqtype)
;   (value2: (_: key2 -> Type))
;   (m1: FStar.DependentMap.t key1 value1)
;   (m2: FStar.DependentMap.t key2 value2)
;   (k2: key2)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) Prims.hasEq (FStar.Pervasives.either key1 key2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.DependentMap.sel_concat_r’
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
   ;; def=FStar.DependentMap.fsti(162,0-170,64); use=FStar.DependentMap.fsti(162,0-170,64)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___132))
       (HasType @x2 Prims.eqtype)
       (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 uu___132))
       (HasType @x4 (FStar.DependentMap.t uu___132 @x0 @x1))
       (HasType @x5 (FStar.DependentMap.t uu___132 @x2 @x3))
       (HasType @x6 @x2)
       (HasType @x7 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fsti(170,27-170,33)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fsti(170,27-170,33)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.DependentMap.fsti(170,27-170,33)
        (Prims.hasEq U_zero (FStar.Pervasives.either U_zero U_zero @x0 @x2)))))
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

; QUERY ID: (FStar.DependentMap.sel_concat_r, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___132 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.concat_value@tok @u0) @x1) @x2) @x3)
       @x4)
      @x5))
    :pattern ((FStar.DependentMap.concat_value @u0 @x1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_f0ec88241fc2e639a56d8fe232882ffc))
  :named @kick_partial_app_f0ec88241fc2e639a56d8fe232882ffc))
; Encoding query formula : forall (key1: Prims.eqtype)
;   (value1: (_: key1 -> Type))
;   (key2: Prims.eqtype)
;   (value2: (_: key2 -> Type))
;   (m1: FStar.DependentMap.t key1 value1)
;   (m2: FStar.DependentMap.t key2 value2)
;   (k2: key2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.DependentMap.sel (FStar.DependentMap.concat m1 m2) (FStar.Pervasives.Inr k2) ==
;         FStar.DependentMap.sel m2 k2 ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_concat_r’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___132))
       (HasType @x2 Prims.eqtype)
       (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 uu___132))
       (HasType @x4 (FStar.DependentMap.t uu___132 @x0 @x1))
       (HasType @x5 (FStar.DependentMap.t uu___132 @x2 @x3))
       (HasType @x6 @x2))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(112,7-112,9)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=FStar.DependentMap.fsti(170,21-170,63); use=FStar.DependentMap.fst(112,7-112,9)
              (or
               label_2
               ;; def=FStar.DependentMap.fsti(170,21-170,63); use=FStar.DependentMap.fst(112,7-112,9)
               (=
                (FStar.DependentMap.sel
                 uu___132
                 (FStar.Pervasives.either U_zero U_zero @x0 @x2)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (ApplyTT (FStar.DependentMap.concat_value@tok uu___132) @x0) @x1)
                   @x2)
                  @x3)
                 (FStar.DependentMap.concat uu___132 @x0 @x1 @x2 @x3 @x4 @x5)
                 (FStar.Pervasives.Inr U_zero U_zero @x0 @x2 @x6))
                (FStar.DependentMap.sel uu___132 @x2 @x3 @x5 @x6))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(112,7-112,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(112,7-112,9)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(112,7-112,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(112,7-112,9)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x7 @x8)))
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

; QUERY ID: (FStar.DependentMap.sel_concat_r, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: key2 -> key1
(declare-fun Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d (Term Term) Term)
; interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d
;;; Fact-ids: Name FStar.DependentMap.rename_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(180,8-182,12); use=FStar.DependentMap.fsti(183,13-183,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2))
     (and
      ;; def=FStar.DependentMap.fsti(180,8-182,12); use=FStar.DependentMap.fsti(183,13-183,29)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) @x2))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.DependentMap_interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2)))
    :qid FStar.DependentMap_interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
  :named FStar.DependentMap_interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
; kinding_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d
;;; Fact-ids: Name FStar.DependentMap.rename_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(180,8-182,12); use=FStar.DependentMap.fsti(183,13-183,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
  :named kinding_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
(push) ;; push{1
; universe local constant
(declare-fun uu___68 () Universe)
(declare-fun label_1 () Bool)



(declare-fun Tm_abs_82c4faf4f42a394d924d2e7378a413e7 (Term Universe Term Term) Term)
; typing_Tm_abs_82c4faf4f42a394d924d2e7378a413e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,51-41,56); use=FStar.DependentMap.fst(121,15-121,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_82c4faf4f42a394d924d2e7378a413e7 @x0 @u1 @x2 @x3)
     (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1))
    :pattern ((Tm_abs_82c4faf4f42a394d924d2e7378a413e7 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_82c4faf4f42a394d924d2e7378a413e7))
  :named typing_Tm_abs_82c4faf4f42a394d924d2e7378a413e7))
; interpretation_Tm_abs_82c4faf4f42a394d924d2e7378a413e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,51-41,56); use=FStar.DependentMap.fst(121,15-121,31)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_82c4faf4f42a394d924d2e7378a413e7 @x1 @u2 @x3 @x4) @x0)
     (ApplyTT @x3 (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_82c4faf4f42a394d924d2e7378a413e7 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_82c4faf4f42a394d924d2e7378a413e7))
  :named interpretation_Tm_abs_82c4faf4f42a394d924d2e7378a413e7))


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.DependentMap.__proj__Mkt__item__mappings@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_943c653884a3d0154349bb3766f95d66))
  :named @kick_partial_app_943c653884a3d0154349bb3766f95d66))
; k2: key2 -> value1 (ren k2)
(declare-fun Tm_arrow_8eb0409a9c878445dbc6891b2b5058df (Term Term Term Universe) Term)
; kinding_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(118,8-118,12); use=FStar.DependentMap.fst(121,4-121,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_8eb0409a9c878445dbc6891b2b5058df @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_8eb0409a9c878445dbc6891b2b5058df @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df))
  :named kinding_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(118,8-118,12); use=FStar.DependentMap.fst(121,4-121,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8eb0409a9c878445dbc6891b2b5058df @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8eb0409a9c878445dbc6891b2b5058df @x2 @x3 @x4 @u5)))
    :qid FStar.DependentMap_pre_typing_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df))
  :named FStar.DependentMap_pre_typing_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df))
; interpretation_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(118,8-118,12); use=FStar.DependentMap.fst(121,4-121,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8eb0409a9c878445dbc6891b2b5058df @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.DependentMap.fst(118,8-118,12); use=FStar.DependentMap.fst(121,4-121,63)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (ApplyTT @x2 (ApplyTT @x3 @x5))))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.DependentMap_interpretation_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8eb0409a9c878445dbc6891b2b5058df @x1 @x2 @x3 @u4)))
    :qid FStar.DependentMap_interpretation_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df))
  :named FStar.DependentMap_interpretation_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df))
(declare-fun Tm_abs_8eec75724cc81caad2dc89893317c0d0 (Term Term Term Universe Term Term) Term)
; typing_Tm_abs_8eec75724cc81caad2dc89893317c0d0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(121,43-121,62); use=FStar.DependentMap.fst(121,43-121,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_8eec75724cc81caad2dc89893317c0d0 @x0 @x1 @x2 @u3 @x4 @x5)
     (Tm_arrow_8eb0409a9c878445dbc6891b2b5058df @x0 @x1 @x2 @u3))
    :pattern ((Tm_abs_8eec75724cc81caad2dc89893317c0d0 @x0 @x1 @x2 @u3 @x4 @x5))
    :qid typing_Tm_abs_8eec75724cc81caad2dc89893317c0d0))
  :named typing_Tm_abs_8eec75724cc81caad2dc89893317c0d0))
; interpretation_Tm_abs_8eec75724cc81caad2dc89893317c0d0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(121,43-121,62); use=FStar.DependentMap.fst(121,43-121,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_8eec75724cc81caad2dc89893317c0d0 @x1 @x2 @x3 @u4 @x5 @x6) @x0)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.DependentMap.__proj__Mkt__item__mappings@tok @u4) @x5) @x2)
       @x6)
      (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_8eec75724cc81caad2dc89893317c0d0 @x1 @x2 @x3 @u4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_8eec75724cc81caad2dc89893317c0d0))
  :named interpretation_Tm_abs_8eec75724cc81caad2dc89893317c0d0))
; Encoding query formula : forall (key1: Prims.eqtype)
;   (value1: (_: key1 -> Type))
;   (m: FStar.DependentMap.t key1 value1)
;   (key2: Prims.eqtype)
;   (ren: (_: key2 -> key1)).
;   (* - Could not prove post-condition *)
;   FStar.FunctionalExtensionality.is_restricted key2
;     (FStar.FunctionalExtensionality.on_domain key2 (fun k2 -> m.mappings (ren k2)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rename’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___68))
       (HasType @x2 (FStar.DependentMap.t uu___68 @x0 @x1))
       (HasType @x3 Prims.eqtype)
       (HasType @x4 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x3 @x0)))
      ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(121,15-121,63)
      (or
       label_1
       ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(121,15-121,63)
       (Valid
        ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(121,15-121,63)
        (FStar.FunctionalExtensionality.is_restricted
         U_zero
         uu___68
         @x3
         (Tm_abs_82c4faf4f42a394d924d2e7378a413e7 @x3 uu___68 @x1 @x4)
         (FStar.FunctionalExtensionality.on_domain
          U_zero
          uu___68
          @x3
          (Tm_abs_82c4faf4f42a394d924d2e7378a413e7 @x3 uu___68 @x1 @x4)
          (Tm_abs_8eec75724cc81caad2dc89893317c0d0 @x3 @x1 @x4 uu___68 @x0 @x2))))))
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

; QUERY ID: (FStar.DependentMap.rename, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.DependentMap.rename (Universe Term Term Term Term Term) Term)
(declare-fun FStar.DependentMap.rename_value (Universe Term Term Term Term Term) Term)
(declare-fun FStar.DependentMap.rename_value@tok (Universe) Term)
(declare-fun Tm_abs_82c4faf4f42a394d924d2e7378a413e7 (Term Universe Term Term) Term)
(declare-fun Tm_abs_8eec75724cc81caad2dc89893317c0d0 (Term Term Term Universe Term Term) Term)
; k2: key2 -> value1 (ren k2)
(declare-fun Tm_arrow_8eb0409a9c878445dbc6891b2b5058df (Term Term Term Universe) Term)
; value1: (_: key1 -> Type) -> ren: (_: key2 -> key1) -> k: key2 -> Type
(declare-fun Tm_arrow_b3ccebb4530c62c4a98de271fa41169f (Universe) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.DependentMap.rename; Namespace FStar.DependentMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.DependentMap.__proj__Mkt__item__mappings@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.DependentMap.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_83be2d9418d04abf9d879789fb4b099d))
  :named @kick_partial_app_83be2d9418d04abf9d879789fb4b099d))
; kick_partial_app
;;; Fact-ids: Name FStar.DependentMap.rename; Namespace FStar.DependentMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.DependentMap.rename_value @u0 @x1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.rename_value@tok @u0) @x1) @x2) @x3)
       @x4)
      @x5))
    :pattern ((FStar.DependentMap.rename_value @u0 @x1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_9b523ee8727e05faf5856bb4b52ba7a3))
  :named @kick_partial_app_9b523ee8727e05faf5856bb4b52ba7a3))
; interpretation_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df
;;; Fact-ids: Name FStar.DependentMap.rename; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(118,8-118,12); use=FStar.DependentMap.fst(121,27-121,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8eb0409a9c878445dbc6891b2b5058df @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.DependentMap.fst(118,8-118,12); use=FStar.DependentMap.fst(121,27-121,31)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (ApplyTT @x2 (ApplyTT @x3 @x5))))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.DependentMap_interpretation_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8eb0409a9c878445dbc6891b2b5058df @x1 @x2 @x3 @u4)))
    :qid FStar.DependentMap_interpretation_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df))
  :named FStar.DependentMap_interpretation_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df))
; interpretation_Tm_arrow_b3ccebb4530c62c4a98de271fa41169f
;;; Fact-ids: Name FStar.DependentMap.rename_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(180,8-185,14); use=FStar.DependentMap.fsti(180,14-185,14)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b3ccebb4530c62c4a98de271fa41169f @u1))
     (and
      ;; def=FStar.DependentMap.fsti(180,8-185,14); use=FStar.DependentMap.fsti(180,14-185,14)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
          (HasType @x4 Prims.eqtype)
          (HasType @x5 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x4 @x2))
          (HasType @x6 @x4))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)
          (Tm_type @u1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid FStar.DependentMap_interpretation_Tm_arrow_b3ccebb4530c62c4a98de271fa41169f.1))
      (IsTotFun @x0)
      ;; def=FStar.DependentMap.fsti(180,8-185,14); use=FStar.DependentMap.fsti(180,14-185,14)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.DependentMap_interpretation_Tm_arrow_b3ccebb4530c62c4a98de271fa41169f.2))
      ;; def=FStar.DependentMap.fsti(180,8-185,14); use=FStar.DependentMap.fsti(180,14-185,14)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.DependentMap_interpretation_Tm_arrow_b3ccebb4530c62c4a98de271fa41169f.3))
      ;; def=FStar.DependentMap.fsti(180,8-185,14); use=FStar.DependentMap.fsti(180,14-185,14)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
          (HasType @x4 Prims.eqtype))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.DependentMap_interpretation_Tm_arrow_b3ccebb4530c62c4a98de271fa41169f.4))
      ;; def=FStar.DependentMap.fsti(180,8-185,14); use=FStar.DependentMap.fsti(180,14-185,14)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
          (HasType @x4 Prims.eqtype)
          (HasType @x5 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x4 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.DependentMap_interpretation_Tm_arrow_b3ccebb4530c62c4a98de271fa41169f.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b3ccebb4530c62c4a98de271fa41169f @u1)))
    :qid FStar.DependentMap_interpretation_Tm_arrow_b3ccebb4530c62c4a98de271fa41169f))
  :named FStar.DependentMap_interpretation_Tm_arrow_b3ccebb4530c62c4a98de271fa41169f))
; Equation for FStar.DependentMap.rename
;;; Fact-ids: Name FStar.DependentMap.rename; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(114,4-114,10); use=FStar.DependentMap.fst(114,4-114,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.DependentMap.rename @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.DependentMap.Mkt
      @u0
      @x4
      (Tm_abs_82c4faf4f42a394d924d2e7378a413e7 @x4 @u0 @x2 @x5)
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u0
       @x4
       (Tm_abs_82c4faf4f42a394d924d2e7378a413e7 @x4 @u0 @x2 @x5)
       (Tm_abs_8eec75724cc81caad2dc89893317c0d0 @x4 @x2 @x5 @u0 @x1 @x3))))
    :pattern ((FStar.DependentMap.rename @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.DependentMap.rename))
  :named equation_FStar.DependentMap.rename))
; Equation for FStar.DependentMap.rename_value
;;; Fact-ids: Name FStar.DependentMap.rename_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(179,4-179,16); use=FStar.DependentMap.fsti(179,4-179,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.DependentMap.rename_value @u0 @x1 @x2 @x3 @x4 @x5) (ApplyTT @x2 (ApplyTT @x4 @x5)))
    :pattern ((FStar.DependentMap.rename_value @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.DependentMap.rename_value))
  :named equation_FStar.DependentMap.rename_value))
; function token typing
;;; Fact-ids: Name FStar.DependentMap.rename_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(179,4-179,16); use=FStar.DependentMap.fsti(179,4-179,16)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.DependentMap.rename_value@tok @u0)
     (Tm_arrow_b3ccebb4530c62c4a98de271fa41169f @u0))
    :pattern ((FStar.DependentMap.rename_value@tok @u0))
    :qid function_token_typing_FStar.DependentMap.rename_value))
  :named function_token_typing_FStar.DependentMap.rename_value))
; interpretation_Tm_abs_82c4faf4f42a394d924d2e7378a413e7
;;; Fact-ids: Name FStar.DependentMap.rename; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,51-41,56); use=FStar.DependentMap.fst(121,15-121,31)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_82c4faf4f42a394d924d2e7378a413e7 @x1 @u2 @x3 @x4) @x0)
     (ApplyTT @x3 (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_82c4faf4f42a394d924d2e7378a413e7 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_82c4faf4f42a394d924d2e7378a413e7))
  :named interpretation_Tm_abs_82c4faf4f42a394d924d2e7378a413e7))
; interpretation_Tm_abs_8eec75724cc81caad2dc89893317c0d0
;;; Fact-ids: Name FStar.DependentMap.rename; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(121,43-121,62); use=FStar.DependentMap.fst(121,43-121,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_8eec75724cc81caad2dc89893317c0d0 @x1 @x2 @x3 @u4 @x5 @x6) @x0)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.DependentMap.__proj__Mkt__item__mappings@tok @u4) @x5) @x2)
       @x6)
      (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_8eec75724cc81caad2dc89893317c0d0 @x1 @x2 @x3 @u4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_8eec75724cc81caad2dc89893317c0d0))
  :named interpretation_Tm_abs_8eec75724cc81caad2dc89893317c0d0))
; kinding_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df
;;; Fact-ids: Name FStar.DependentMap.rename; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(118,8-118,12); use=FStar.DependentMap.fst(121,27-121,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_8eb0409a9c878445dbc6891b2b5058df @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_8eb0409a9c878445dbc6891b2b5058df @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df))
  :named kinding_Tm_arrow_8eb0409a9c878445dbc6891b2b5058df))
; kinding_Tm_arrow_b3ccebb4530c62c4a98de271fa41169f
;;; Fact-ids: Name FStar.DependentMap.rename_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(180,8-185,14); use=FStar.DependentMap.fsti(180,14-185,14)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b3ccebb4530c62c4a98de271fa41169f @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b3ccebb4530c62c4a98de271fa41169f @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b3ccebb4530c62c4a98de271fa41169f))
  :named kinding_Tm_arrow_b3ccebb4530c62c4a98de271fa41169f))
; Name-token correspondence
;;; Fact-ids: Name FStar.DependentMap.rename_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(179,4-179,16); use=FStar.DependentMap.fsti(179,4-179,16)
  (forall ((@u0 Universe))
   (! ;; def=FStar.DependentMap.fsti(179,4-179,16); use=FStar.DependentMap.fsti(179,4-179,16)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.rename_value@tok @u0) @x1) @x2) @x3)
         @x4)
        @x5)
       (FStar.DependentMap.rename_value @u0 @x1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.rename_value@tok @u0) @x1) @x2) @x3)
          @x4)
         @x5))
      :pattern ((FStar.DependentMap.rename_value @u0 @x1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.DependentMap.rename_value.1))
    :pattern ((FStar.DependentMap.rename_value@tok @u0))
    :qid token_correspondence_FStar.DependentMap.rename_value))
  :named token_correspondence_FStar.DependentMap.rename_value))
; free var typing
;;; Fact-ids: Name FStar.DependentMap.rename; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(114,4-114,10); use=FStar.DependentMap.fst(114,4-114,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 (FStar.DependentMap.t @u0 @x1 @x2))
      (HasType @x4 Prims.eqtype)
      (HasType @x5 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x4 @x1)))
     (HasType
      (FStar.DependentMap.rename @u0 @x1 @x2 @x3 @x4 @x5)
      (FStar.DependentMap.t
       @u0
       @x4
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.rename_value@tok @u0) @x1) @x2) @x4)
        @x5))))
    :pattern ((FStar.DependentMap.rename @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.DependentMap.rename))
  :named typing_FStar.DependentMap.rename))
; free var typing
;;; Fact-ids: Name FStar.DependentMap.rename_value; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(179,4-179,16); use=FStar.DependentMap.fsti(179,4-179,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 Prims.eqtype)
      (HasType @x4 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x3 @x1))
      (HasType @x5 @x3))
     (HasType (FStar.DependentMap.rename_value @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :pattern ((FStar.DependentMap.rename_value @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.DependentMap.rename_value))
  :named typing_FStar.DependentMap.rename_value))
; typing_Tm_abs_82c4faf4f42a394d924d2e7378a413e7
;;; Fact-ids: Name FStar.DependentMap.rename; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,51-41,56); use=FStar.DependentMap.fst(121,15-121,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_82c4faf4f42a394d924d2e7378a413e7 @x0 @u1 @x2 @x3)
     (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1))
    :pattern ((Tm_abs_82c4faf4f42a394d924d2e7378a413e7 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_82c4faf4f42a394d924d2e7378a413e7))
  :named typing_Tm_abs_82c4faf4f42a394d924d2e7378a413e7))
; typing_Tm_abs_8eec75724cc81caad2dc89893317c0d0
;;; Fact-ids: Name FStar.DependentMap.rename; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(121,43-121,62); use=FStar.DependentMap.fst(121,43-121,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_8eec75724cc81caad2dc89893317c0d0 @x0 @x1 @x2 @u3 @x4 @x5)
     (Tm_arrow_8eb0409a9c878445dbc6891b2b5058df @x0 @x1 @x2 @u3))
    :pattern ((Tm_abs_8eec75724cc81caad2dc89893317c0d0 @x0 @x1 @x2 @u3 @x4 @x5))
    :qid typing_Tm_abs_8eec75724cc81caad2dc89893317c0d0))
  :named typing_Tm_abs_8eec75724cc81caad2dc89893317c0d0))
(push) ;; push{1
; universe local constant
(declare-fun uu___111 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.DependentMap.rename_value @u0 @x1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.DependentMap.rename_value@tok @u0) @x1) @x2) @x3)
       @x4)
      @x5))
    :pattern ((FStar.DependentMap.rename_value @u0 @x1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_f880782adb80dea4a212a4d44b9d84d6))
  :named @kick_partial_app_f880782adb80dea4a212a4d44b9d84d6))
; Encoding query formula : forall (key1: Prims.eqtype)
;   (value1: (_: key1 -> Type))
;   (m: FStar.DependentMap.t key1 value1)
;   (key2: Prims.eqtype)
;   (ren: (_: key2 -> key1))
;   (k2: key2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.DependentMap.sel (FStar.DependentMap.rename m ren) k2 ==
;         FStar.DependentMap.sel m (ren k2) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_rename’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___111))
       (HasType @x2 (FStar.DependentMap.t uu___111 @x0 @x1))
       (HasType @x3 Prims.eqtype)
       (HasType @x4 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x3 @x0))
       (HasType @x5 @x3))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(130,66-130,68)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.DependentMap.fst(130,21-130,62); use=FStar.DependentMap.fst(130,66-130,68)
              (or
               label_2
               ;; def=FStar.DependentMap.fst(130,21-130,62); use=FStar.DependentMap.fst(130,66-130,68)
               (=
                (FStar.DependentMap.sel
                 uu___111
                 @x3
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (ApplyTT (FStar.DependentMap.rename_value@tok uu___111) @x0) @x1)
                   @x3)
                  @x4)
                 (FStar.DependentMap.rename uu___111 @x0 @x1 @x2 @x3 @x4)
                 @x5)
                (FStar.DependentMap.sel uu___111 @x0 @x1 @x2 (ApplyTT @x4 @x5)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(130,66-130,68)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(130,66-130,68)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(130,66-130,68)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(130,66-130,68)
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

; QUERY ID: (FStar.DependentMap.sel_rename, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___60 () Universe)
; universe local constant
(declare-fun uu___61 () Universe)
(declare-fun label_1 () Bool)


; k: key -> _: value1 k -> value2 k
(declare-fun Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 (Term Term Term Universe Universe) Term)
; kinding_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(133,8-135,47); use=FStar.DependentMap.fst(135,14-135,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (HasType
     (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x0 @x1 @x2 @u3 @u4)
     (Tm_type (U_max @u3 @u4)))
    :pattern
     ((HasType
       (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x0 @x1 @x2 @u3 @u4)
       (Tm_type (U_max @u3 @u4))))
    :qid kinding_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9))
  :named kinding_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(133,8-135,47); use=FStar.DependentMap.fst(135,14-135,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@u6 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x2 @x3 @x4 @u5 @u6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x2 @x3 @x4 @u5 @u6)))
    :qid FStar.DependentMap_pre_typing_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9))
  :named FStar.DependentMap_pre_typing_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9))
; interpretation_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(133,8-135,47); use=FStar.DependentMap.fst(135,14-135,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x1 @x2 @x3 @u4 @u5))
     (and
      ;; def=FStar.DependentMap.fst(133,8-135,47); use=FStar.DependentMap.fst(135,14-135,47)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x6 @x1) (HasType @x7 (ApplyTT @x2 @x6)))
         (HasType (ApplyTT (ApplyTT @x0 @x6) @x7) (ApplyTT @x3 @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.DependentMap_interpretation_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9.1))
      (IsTotFun @x0)
      ;; def=FStar.DependentMap.fst(133,8-135,47); use=FStar.DependentMap.fst(135,14-135,47)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 @x1) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.DependentMap_interpretation_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x1 @x2 @x3 @u4 @u5)))
    :qid FStar.DependentMap_interpretation_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9))
  :named FStar.DependentMap_interpretation_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9))

(declare-fun
 Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1
 (Term Term Universe Term Universe Term Term)
 Term)
; typing_Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(137,66-137,79); use=FStar.DependentMap.fst(137,66-137,79)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1 @x0 @x1 @u2 @x3 @u4 @x5 @x6)
     (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x0 @x1 @u2))
    :pattern ((Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1 @x0 @x1 @u2 @x3 @u4 @x5 @x6))
    :qid typing_Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1))
  :named typing_Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1))
; interpretation_Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.DependentMap.fst(137,66-137,79); use=FStar.DependentMap.fst(137,66-137,79)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@u5 Universe) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1 @x1 @x2 @u3 @x4 @u5 @x6 @x7) @x0)
     (ApplyTT (ApplyTT @x4 @x0) (FStar.DependentMap.sel @u5 @x1 @x6 @x7 @x0)))
    :pattern ((ApplyTT (Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1 @x1 @x2 @u3 @x4 @u5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1))
  :named interpretation_Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1))
; Encoding query formula : forall (key: Prims.eqtype)
;   (value1: (_: key -> Type))
;   (value2: (_: key -> Type))
;   (f: (k: key -> _: value1 k -> value2 k))
;   (m: FStar.DependentMap.t key value1).
;   (* - Could not prove post-condition *)
;   FStar.FunctionalExtensionality.is_restricted key
;     (FStar.FunctionalExtensionality.on_domain key (fun k -> f k (FStar.DependentMap.sel m k)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let map’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___60))
       (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___61))
       (HasType @x3 (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x0 @x1 @x2 uu___60 uu___61))
       (HasType @x4 (FStar.DependentMap.t uu___60 @x0 @x1)))
      ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(137,40-137,80)
      (or
       label_1
       ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(137,40-137,80)
       (Valid
        ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.DependentMap.fst(137,40-137,80)
        (FStar.FunctionalExtensionality.is_restricted
         U_zero
         uu___61
         @x0
         @x2
         (FStar.FunctionalExtensionality.on_domain
          U_zero
          uu___61
          @x0
          @x2
          (Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1 @x0 @x2 uu___61 @x3 uu___60 @x1 @x4))))))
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

; QUERY ID: (FStar.DependentMap.map, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.DependentMap.map (Universe Universe Term Term Term Term Term) Term)
(declare-fun
 Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1
 (Term Term Universe Term Universe Term Term)
 Term)
; k: key -> _: value1 k -> value2 k
(declare-fun Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 (Term Term Term Universe Universe) Term)
; interpretation_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9
;;; Fact-ids: Name FStar.DependentMap.map; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(210,8-212,47); use=FStar.DependentMap.fst(132,4-132,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x1 @x2 @x3 @u4 @u5))
     (and
      ;; def=FStar.DependentMap.fsti(210,8-212,47); use=FStar.DependentMap.fst(132,4-132,7)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x6 @x1) (HasType @x7 (ApplyTT @x2 @x6)))
         (HasType (ApplyTT (ApplyTT @x0 @x6) @x7) (ApplyTT @x3 @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.DependentMap_interpretation_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9.1))
      (IsTotFun @x0)
      ;; def=FStar.DependentMap.fsti(210,8-212,47); use=FStar.DependentMap.fst(132,4-132,7)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 @x1) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.DependentMap_interpretation_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x1 @x2 @x3 @u4 @u5)))
    :qid FStar.DependentMap_interpretation_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9))
  :named FStar.DependentMap_interpretation_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9))
; Equation for FStar.DependentMap.map
;;; Fact-ids: Name FStar.DependentMap.map; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(132,4-132,7); use=FStar.DependentMap.fst(132,4-132,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.DependentMap.map @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (FStar.DependentMap.Mkt
      @u1
      @x2
      @x4
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u1
       @x2
       @x4
       (Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1 @x2 @x4 @u1 @x5 @u0 @x3 @x6))))
    :pattern ((FStar.DependentMap.map @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_FStar.DependentMap.map))
  :named equation_FStar.DependentMap.map))
; interpretation_Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1
;;; Fact-ids: Name FStar.DependentMap.map; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(137,66-137,79); use=FStar.DependentMap.fst(137,66-137,79)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@u5 Universe) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1 @x1 @x2 @u3 @x4 @u5 @x6 @x7) @x0)
     (ApplyTT (ApplyTT @x4 @x0) (FStar.DependentMap.sel @u5 @x1 @x6 @x7 @x0)))
    :pattern ((ApplyTT (Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1 @x1 @x2 @u3 @x4 @u5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1))
  :named interpretation_Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1))
; kinding_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9
;;; Fact-ids: Name FStar.DependentMap.map; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fsti(210,8-212,47); use=FStar.DependentMap.fst(132,4-132,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (HasType
     (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x0 @x1 @x2 @u3 @u4)
     (Tm_type (U_max @u4 @u3)))
    :pattern
     ((HasType
       (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x0 @x1 @x2 @u3 @u4)
       (Tm_type (U_max @u4 @u3))))
    :qid kinding_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9))
  :named kinding_Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9))
; free var typing
;;; Fact-ids: Name FStar.DependentMap.map; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(132,4-132,7); use=FStar.DependentMap.fst(132,4-132,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 Prims.eqtype)
      (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u0))
      (HasType @x4 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
      (HasType @x5 (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x2 @x3 @x4 @u0 @u1))
      (HasType @x6 (FStar.DependentMap.t @u0 @x2 @x3)))
     (HasType
      (FStar.DependentMap.map @u0 @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.DependentMap.t @u1 @x2 @x4)))
    :pattern ((FStar.DependentMap.map @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.DependentMap.map))
  :named typing_FStar.DependentMap.map))
; typing_Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1
;;; Fact-ids: Name FStar.DependentMap.map; Namespace FStar.DependentMap
(assert
 (! ;; def=FStar.DependentMap.fst(137,66-137,79); use=FStar.DependentMap.fst(137,66-137,79)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1 @x0 @x1 @u2 @x3 @u4 @x5 @x6)
     (Tm_arrow_0e3084191091a309744bcd4f7e969983 @x0 @x1 @u2))
    :pattern ((Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1 @x0 @x1 @u2 @x3 @u4 @x5 @x6))
    :qid typing_Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1))
  :named typing_Tm_abs_5ff4cba95f45e74f55a8fb8f615e5fc1))
(push) ;; push{1
; universe local constant
(declare-fun uu___185 () Universe)
; universe local constant
(declare-fun uu___186 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (key: Prims.eqtype)
;   (value1: (_: key -> Type))
;   (value2: (_: key -> Type))
;   (f: (k: key -> _: value1 k -> value2 k))
;   (m: FStar.DependentMap.t key value1)
;   (k: key).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.DependentMap.sel (FStar.DependentMap.map f m) k == f k (FStar.DependentMap.sel m k) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_map’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___185))
       (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___186))
       (HasType @x3 (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x0 @x1 @x2 uu___185 uu___186))
       (HasType @x4 (FStar.DependentMap.t uu___185 @x0 @x1))
       (HasType @x5 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(145,7-145,9)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.DependentMap.fsti(223,21-223,55); use=FStar.DependentMap.fst(145,7-145,9)
              (or
               label_2
               ;; def=FStar.DependentMap.fsti(223,21-223,55); use=FStar.DependentMap.fst(145,7-145,9)
               (=
                (FStar.DependentMap.sel
                 uu___186
                 @x0
                 @x2
                 (FStar.DependentMap.map uu___185 uu___186 @x0 @x1 @x2 @x3 @x4)
                 @x5)
                (ApplyTT (ApplyTT @x3 @x5) (FStar.DependentMap.sel uu___185 @x0 @x1 @x4 @x5)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(145,7-145,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(145,7-145,9)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(145,7-145,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(145,7-145,9)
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

; QUERY ID: (FStar.DependentMap.sel_map, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.DependentMap.equal_elim
;;; Fact-ids: Name FStar.DependentMap.equal_elim; Namespace FStar.DependentMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 (FStar.DependentMap.t @u0 @x1 @x2))
      (HasType @x4 (FStar.DependentMap.t @u0 @x1 @x2))
      ;; def=FStar.DependentMap.fsti(100,22-100,35); use=FStar.DependentMap.fst(57,4-57,14)
      (Valid
       ;; def=FStar.DependentMap.fsti(100,22-100,35); use=FStar.DependentMap.fst(57,4-57,14)
       (FStar.DependentMap.equal @u0 @x1 @x2 @x3 @x4)))
     ;; def=FStar.DependentMap.fsti(100,46-100,56); use=FStar.DependentMap.fst(57,4-57,14)
     (= @x3 @x4))
    :pattern ((FStar.DependentMap.equal @u0 @x1 @x2 @x3 @x4))
    :qid lemma_FStar.DependentMap.equal_elim))
  :named lemma_FStar.DependentMap.equal_elim))
; Lemma: FStar.DependentMap.sel_map
;;; Fact-ids: Name FStar.DependentMap.sel_map; Namespace FStar.DependentMap
(assert
 (! (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x2 Prims.eqtype)
      (HasType @x3 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u0))
      (HasType @x4 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x2 @u1))
      (HasType @x5 (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x2 @x3 @x4 @u0 @u1))
      (HasType @x6 (FStar.DependentMap.t @u0 @x2 @x3))
      (HasType @x7 @x2))
     ;; def=FStar.DependentMap.fsti(223,21-223,55); use=FStar.DependentMap.fst(139,4-139,11)
     (=
      (FStar.DependentMap.sel @u1 @x2 @x4 (FStar.DependentMap.map @u0 @u1 @x2 @x3 @x4 @x5 @x6) @x7)
      (ApplyTT (ApplyTT @x5 @x7) (FStar.DependentMap.sel @u0 @x2 @x3 @x6 @x7))))
    :pattern
     ((FStar.DependentMap.sel @u1 @x2 @x4 (FStar.DependentMap.map @u0 @u1 @x2 @x3 @x4 @x5 @x6) @x7))
    :qid lemma_FStar.DependentMap.sel_map))
  :named lemma_FStar.DependentMap.sel_map))
; Lemma: FStar.DependentMap.sel_upd_other
;;; Fact-ids: Name FStar.DependentMap.sel_upd_other; Namespace FStar.DependentMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u0))
      (HasType @x3 (FStar.DependentMap.t @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 (ApplyTT @x2 @x4))
      (HasType @x6 @x1)
      ;; def=FStar.DependentMap.fsti(80,22-80,31); use=FStar.DependentMap.fst(41,4-41,17)
      (not (= @x6 @x4)))
     ;; def=FStar.DependentMap.fsti(81,15-81,47); use=FStar.DependentMap.fst(41,4-41,17)
     (=
      (FStar.DependentMap.sel @u0 @x1 @x2 (FStar.DependentMap.upd @u0 @x1 @x2 @x3 @x4 @x5) @x6)
      (FStar.DependentMap.sel @u0 @x1 @x2 @x3 @x6)))
    :pattern
     ((FStar.DependentMap.sel @u0 @x1 @x2 (FStar.DependentMap.upd @u0 @x1 @x2 @x3 @x4 @x5) @x6))
    :qid lemma_FStar.DependentMap.sel_upd_other))
  :named lemma_FStar.DependentMap.sel_upd_other))
(push) ;; push{1
; universe local constant
(declare-fun uu___222 () Universe)
; universe local constant
(declare-fun uu___223 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (key: Prims.eqtype)
;   (value1: (_: key -> Type))
;   (value2: (_: key -> Type))
;   (f: (k: key -> _: value1 k -> value2 k))
;   (m: FStar.DependentMap.t key value1)
;   (k: key)
;   (v: value1 k).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.DependentMap.map f (FStar.DependentMap.upd m k v) ==
;         FStar.DependentMap.upd (FStar.DependentMap.map f m) k (f k v) ==>
;         p pure_result) ==>
;     FStar.DependentMap.equal (FStar.DependentMap.map f (FStar.DependentMap.upd m k v))
;       (FStar.DependentMap.upd (FStar.DependentMap.map f m) k (f k v)) /\
;     (forall (pure_result: Prims.unit).
;         FStar.DependentMap.map f (FStar.DependentMap.upd m k v) ==
;         FStar.DependentMap.upd (FStar.DependentMap.map f m) k (f k v) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let map_upd’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___222))
       (HasType @x2 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 uu___223))
       (HasType @x3 (Tm_arrow_e4cdb6527628e2d7b73f0d6e0e6700c9 @x0 @x1 @x2 uu___222 uu___223))
       (HasType @x4 (FStar.DependentMap.t uu___222 @x0 @x1))
       (HasType @x5 @x0)
       (HasType @x6 (ApplyTT @x1 @x5)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(154,7-154,76)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=FStar.DependentMap.fsti(234,21-234,67); use=FStar.DependentMap.fst(154,7-154,76)
              (or
               label_2
               ;; def=FStar.DependentMap.fsti(234,21-234,67); use=FStar.DependentMap.fst(154,7-154,76)
               (=
                (FStar.DependentMap.map
                 uu___222
                 uu___223
                 @x0
                 @x1
                 @x2
                 @x3
                 (FStar.DependentMap.upd uu___222 @x0 @x1 @x4 @x5 @x6))
                (FStar.DependentMap.upd
                 uu___223
                 @x0
                 @x2
                 (FStar.DependentMap.map uu___222 uu___223 @x0 @x1 @x2 @x3 @x4)
                 @x5
                 (ApplyTT (ApplyTT @x3 @x5) @x6)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(154,7-154,76)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(154,7-154,76)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(154,7-154,76)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(154,7-154,76)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.DependentMap.fst(154,7-154,76)
         (and
          ;; def=FStar.DependentMap.fsti(100,22-100,35); use=FStar.DependentMap.fst(154,7-154,17)
          (or
           label_3
           ;; def=FStar.DependentMap.fsti(100,22-100,35); use=FStar.DependentMap.fst(154,7-154,17)
           (Valid
            ;; def=FStar.DependentMap.fsti(100,22-100,35); use=FStar.DependentMap.fst(154,7-154,17)
            (FStar.DependentMap.equal
             uu___223
             @x0
             @x2
             (FStar.DependentMap.map
              uu___222
              uu___223
              @x0
              @x1
              @x2
              @x3
              (FStar.DependentMap.upd uu___222 @x0 @x1 @x4 @x5 @x6))
             (FStar.DependentMap.upd
              uu___223
              @x0
              @x2
              (FStar.DependentMap.map uu___222 uu___223 @x0 @x1 @x2 @x3 @x4)
              @x5
              (ApplyTT (ApplyTT @x3 @x5) @x6)))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.DependentMap.fst(154,7-154,76)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 Prims.unit)
              ;; def=FStar.DependentMap.fsti(100,46-100,56); use=FStar.DependentMap.fst(154,7-154,17)
              (=
               (FStar.DependentMap.map
                uu___222
                uu___223
                @x0
                @x1
                @x2
                @x3
                (FStar.DependentMap.upd uu___222 @x0 @x1 @x4 @x5 @x6))
               (FStar.DependentMap.upd
                uu___223
                @x0
                @x2
                (FStar.DependentMap.map uu___222 uu___223 @x0 @x1 @x2 @x3 @x4)
                @x5
                (ApplyTT (ApplyTT @x3 @x5) @x6))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(154,7-154,76)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.DependentMap.fst(154,7-154,76)
              (ApplyTT @x7 @x8)))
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

; QUERY ID: (FStar.DependentMap.map_upd, 1)
; STATUS: unsat
