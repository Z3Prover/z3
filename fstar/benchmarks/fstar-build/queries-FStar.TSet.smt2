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
(declare-fun FStar.FunctionalExtensionality.restricted_t (Universe Universe Term Term) Term)
(declare-fun FStar.TSet.empty (Universe Term) Term)
(declare-fun FStar.TSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.TSet.set (Universe Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_1bbc23c3571c5dc26d81cde948edf95a (Term Universe) Term)
(declare-fun Tm_abs_50502567470746996676d56d9689017e (Term Universe) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
; _: a -> Type0
(declare-fun Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f (Term Universe) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f
;;; Fact-ids: Name FStar.TSet.set; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(23,8-23,9); use=FStar.TSet.fst(23,14-23,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x1 @u2))
     (and
      ;; def=FStar.TSet.fst(23,8-23,9); use=FStar.TSet.fst(23,14-23,28)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.TSet_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x1 @u2)))
    :qid FStar.TSet_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
  :named FStar.TSet_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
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
; Equation for FStar.TSet.empty
;;; Fact-ids: Name FStar.TSet.empty; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(29,4-29,9); use=FStar.TSet.fst(29,4-29,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.TSet.empty @u0 @x1)
     (FStar.FunctionalExtensionality.on_domain
      @u0
      U_zero
      @x1
      (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x1 @u0)
      (Tm_abs_50502567470746996676d56d9689017e @x1 @u0)))
    :pattern ((FStar.TSet.empty @u0 @x1))
    :qid equation_FStar.TSet.empty))
  :named equation_FStar.TSet.empty))
; Equation for FStar.TSet.mem
;;; Fact-ids: Name FStar.TSet.mem; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(27,4-27,7); use=FStar.TSet.fst(27,4-27,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.TSet.mem @u0 @x1 @x2 @x3) (ApplyTT @x3 @x2))
    :pattern ((FStar.TSet.mem @u0 @x1 @x2 @x3))
    :qid equation_FStar.TSet.mem))
  :named equation_FStar.TSet.mem))
; Equation for FStar.TSet.set
;;; Fact-ids: Name FStar.TSet.set; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(23,4-23,7); use=FStar.TSet.fst(23,4-23,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.TSet.set @u0 @x1)
     (FStar.FunctionalExtensionality.restricted_t
      @u0
      U_zero
      @x1
      (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x1 @u0)))
    :pattern ((FStar.TSet.set @u0 @x1))
    :qid equation_FStar.TSet.set))
  :named equation_FStar.TSet.set))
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
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; interpretation_Tm_abs_1bbc23c3571c5dc26d81cde948edf95a
;;; Fact-ids: Name FStar.TSet.set; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(23,39-23,43); use=FStar.TSet.fst(23,39-23,43)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (= (ApplyTT (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x1 @u2) @x0) Prims.prop)
    :pattern ((ApplyTT (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x1 @u2) @x0))
    :qid interpretation_Tm_abs_1bbc23c3571c5dc26d81cde948edf95a))
  :named interpretation_Tm_abs_1bbc23c3571c5dc26d81cde948edf95a))
; interpretation_Tm_abs_50502567470746996676d56d9689017e
;;; Fact-ids: Name FStar.TSet.empty; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(29,63-29,68); use=FStar.TSet.fst(29,63-29,68)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (= (ApplyTT (Tm_abs_50502567470746996676d56d9689017e @x1 @u2) @x0) Prims.l_False)
    :pattern ((ApplyTT (Tm_abs_50502567470746996676d56d9689017e @x1 @u2) @x0))
    :qid interpretation_Tm_abs_50502567470746996676d56d9689017e))
  :named interpretation_Tm_abs_50502567470746996676d56d9689017e))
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
; kinding_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f
;;; Fact-ids: Name FStar.TSet.set; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(23,8-23,9); use=FStar.TSet.fst(23,14-23,28)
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name FStar.TSet.empty; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(29,4-29,9); use=FStar.TSet.fst(29,4-29,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.TSet.empty @u0 @x1) (FStar.TSet.set @u0 @x1)))
    :pattern ((FStar.TSet.empty @u0 @x1))
    :qid typing_FStar.TSet.empty))
  :named typing_FStar.TSet.empty))
; free var typing
;;; Fact-ids: Name FStar.TSet.mem; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(27,4-27,7); use=FStar.TSet.fst(27,4-27,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.TSet.set @u0 @x1)))
     (HasType (FStar.TSet.mem @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.TSet.mem @u0 @x1 @x2 @x3))
    :qid typing_FStar.TSet.mem))
  :named typing_FStar.TSet.mem))
; free var typing
;;; Fact-ids: Name FStar.TSet.set; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(23,4-23,7); use=FStar.TSet.fst(23,4-23,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.TSet.set @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.TSet.set @u0 @x1))
    :qid typing_FStar.TSet.set))
  :named typing_FStar.TSet.set))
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
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; typing_Tm_abs_1bbc23c3571c5dc26d81cde948edf95a
;;; Fact-ids: Name FStar.TSet.set; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(23,39-23,43); use=FStar.TSet.fst(23,39-23,43)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x0 @u1)
     (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x0 @u1))
    :pattern ((Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x0 @u1))
    :qid typing_Tm_abs_1bbc23c3571c5dc26d81cde948edf95a))
  :named typing_Tm_abs_1bbc23c3571c5dc26d81cde948edf95a))
; typing_Tm_abs_50502567470746996676d56d9689017e
;;; Fact-ids: Name FStar.TSet.empty; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(29,63-29,68); use=FStar.TSet.fst(29,63-29,68)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_50502567470746996676d56d9689017e @x0 @u1)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_50502567470746996676d56d9689017e @x0 @u1))
    :qid typing_Tm_abs_50502567470746996676d56d9689017e))
  :named typing_Tm_abs_50502567470746996676d56d9689017e))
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
(declare-fun uu___57 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type) (_: _).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). ~(FStar.TSet.mem _ FStar.TSet.empty) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mem_empty’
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
      (and (HasType @x0 (Tm_type uu___57)) (HasType @x1 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.TSet.fst(36,30-36,32)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.TSet.fsti(45,12-45,29); use=FStar.TSet.fst(36,30-36,32)
              (or
               label_2
               ;; def=FStar.TSet.fsti(45,12-45,29); use=FStar.TSet.fst(36,30-36,32)
               (not
                ;; def=FStar.TSet.fsti(45,15-45,28); use=FStar.TSet.fst(36,30-36,32)
                (Valid
                 ;; def=FStar.TSet.fsti(45,15-45,28); use=FStar.TSet.fst(36,30-36,32)
                 (FStar.TSet.mem uu___57 @x0 @x1 (FStar.TSet.empty uu___57 @x0))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(36,30-36,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(36,30-36,32)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(36,30-36,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(36,30-36,32)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.TSet.mem_empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.TSet.singleton (Universe Term Term) Term)
(declare-fun Tm_abs_ba24768928823bdb773772d355cf1c5d (Term Universe Term) Term)
; Equation for FStar.TSet.singleton
;;; Fact-ids: Name FStar.TSet.singleton; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(30,4-30,13); use=FStar.TSet.fst(30,4-30,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.TSet.singleton @u0 @x1 @x2)
     (FStar.FunctionalExtensionality.on_domain
      @u0
      U_zero
      @x1
      (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x1 @u0)
      (Tm_abs_ba24768928823bdb773772d355cf1c5d @x1 @u0 @x2)))
    :pattern ((FStar.TSet.singleton @u0 @x1 @x2))
    :qid equation_FStar.TSet.singleton))
  :named equation_FStar.TSet.singleton))
; interpretation_Tm_abs_ba24768928823bdb773772d355cf1c5d
;;; Fact-ids: Name FStar.TSet.singleton; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(30,63-30,69); use=FStar.TSet.fst(30,63-30,69)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_ba24768928823bdb773772d355cf1c5d @x1 @u2 @x3) @x0)
     (Prims.eq2 @u2 @x1 @x0 @x3))
    :pattern ((ApplyTT (Tm_abs_ba24768928823bdb773772d355cf1c5d @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_ba24768928823bdb773772d355cf1c5d))
  :named interpretation_Tm_abs_ba24768928823bdb773772d355cf1c5d))
; free var typing
;;; Fact-ids: Name FStar.TSet.singleton; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(30,4-30,13); use=FStar.TSet.fst(30,4-30,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.TSet.singleton @u0 @x1 @x2) (FStar.TSet.set @u0 @x1)))
    :pattern ((FStar.TSet.singleton @u0 @x1 @x2))
    :qid typing_FStar.TSet.singleton))
  :named typing_FStar.TSet.singleton))
; typing_Tm_abs_ba24768928823bdb773772d355cf1c5d
;;; Fact-ids: Name FStar.TSet.singleton; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(30,63-30,69); use=FStar.TSet.fst(30,63-30,69)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_ba24768928823bdb773772d355cf1c5d @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_ba24768928823bdb773772d355cf1c5d @x0 @u1 @x2))
    :qid typing_Tm_abs_ba24768928823bdb773772d355cf1c5d))
  :named typing_Tm_abs_ba24768928823bdb773772d355cf1c5d))
(push) ;; push{1
; universe local constant
(declare-fun uu___70 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type) (_: _) (_: _).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (FStar.TSet.mem _ (FStar.TSet.singleton _) <==> _ == _) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mem_singleton’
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
      (and (HasType @x0 (Tm_type uu___70)) (HasType @x1 @x0) (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.TSet.fst(37,30-37,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.TSet.fsti(50,12-50,45); use=FStar.TSet.fst(37,30-37,32)
              (or
               label_2
               ;; def=FStar.TSet.fsti(50,12-50,45); use=FStar.TSet.fst(37,30-37,32)
               (iff
                ;; def=FStar.TSet.fsti(50,13-50,32); use=FStar.TSet.fst(37,30-37,32)
                (Valid
                 ;; def=FStar.TSet.fsti(50,13-50,32); use=FStar.TSet.fst(37,30-37,32)
                 (FStar.TSet.mem uu___70 @x0 @x2 (FStar.TSet.singleton uu___70 @x0 @x1)))
                ;; def=FStar.TSet.fsti(50,38-50,44); use=FStar.TSet.fst(37,30-37,32)
                (= @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(37,30-37,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(37,30-37,32)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(37,30-37,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(37,30-37,32)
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

; QUERY ID: (FStar.TSet.mem_singleton, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.TSet.union (Universe Term Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Tm_abs_bea7e372408dd03a885bc8eaf9c0575d (Term Universe Term Term) Term)
; Equation for FStar.TSet.union
;;; Fact-ids: Name FStar.TSet.union; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(31,4-31,9); use=FStar.TSet.fst(31,4-31,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.TSet.union @u0 @x1 @x2 @x3)
     (FStar.FunctionalExtensionality.on_domain
      @u0
      U_zero
      @x1
      (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x1 @u0)
      (Tm_abs_bea7e372408dd03a885bc8eaf9c0575d @x1 @u0 @x2 @x3)))
    :pattern ((FStar.TSet.union @u0 @x1 @x2 @x3))
    :qid equation_FStar.TSet.union))
  :named equation_FStar.TSet.union))
; interpretation_Tm_abs_bea7e372408dd03a885bc8eaf9c0575d
;;; Fact-ids: Name FStar.TSet.union; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(31,63-31,75); use=FStar.TSet.fst(31,63-31,75)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_bea7e372408dd03a885bc8eaf9c0575d @x1 @u2 @x3 @x4) @x0)
     (Prims.l_or (ApplyTT @x3 @x0) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_bea7e372408dd03a885bc8eaf9c0575d @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_bea7e372408dd03a885bc8eaf9c0575d))
  :named interpretation_Tm_abs_bea7e372408dd03a885bc8eaf9c0575d))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; free var typing
;;; Fact-ids: Name FStar.TSet.union; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(31,4-31,9); use=FStar.TSet.fst(31,4-31,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.TSet.set @u0 @x1))
      (HasType @x3 (FStar.TSet.set @u0 @x1)))
     (HasType (FStar.TSet.union @u0 @x1 @x2 @x3) (FStar.TSet.set @u0 @x1)))
    :pattern ((FStar.TSet.union @u0 @x1 @x2 @x3))
    :qid typing_FStar.TSet.union))
  :named typing_FStar.TSet.union))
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
; typing_Tm_abs_bea7e372408dd03a885bc8eaf9c0575d
;;; Fact-ids: Name FStar.TSet.union; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(31,63-31,75); use=FStar.TSet.fst(31,63-31,75)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_bea7e372408dd03a885bc8eaf9c0575d @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_bea7e372408dd03a885bc8eaf9c0575d @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_bea7e372408dd03a885bc8eaf9c0575d))
  :named typing_Tm_abs_bea7e372408dd03a885bc8eaf9c0575d))
(push) ;; push{1
; universe local constant
(declare-fun uu___91 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type) (_: _) (_: FStar.TSet.set _) (_: FStar.TSet.set _).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.TSet.mem _ (FStar.TSet.union _ _) == (FStar.TSet.mem _ _ \/ FStar.TSet.mem _ _) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mem_union’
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
       (HasType @x0 (Tm_type uu___91))
       (HasType @x1 @x0)
       (HasType @x2 (FStar.TSet.set uu___91 @x0))
       (HasType @x3 (FStar.TSet.set uu___91 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.TSet.fst(38,30-38,32)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.TSet.fsti(55,12-55,59); use=FStar.TSet.fst(38,30-38,32)
              (or
               label_2
               ;; def=FStar.TSet.fsti(55,12-55,59); use=FStar.TSet.fst(38,30-38,32)
               (=
                (FStar.TSet.mem uu___91 @x0 @x1 (FStar.TSet.union uu___91 @x0 @x2 @x3))
                (Prims.l_or
                 (FStar.TSet.mem uu___91 @x0 @x1 @x2)
                 (FStar.TSet.mem uu___91 @x0 @x1 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(38,30-38,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(38,30-38,32)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(38,30-38,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(38,30-38,32)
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

; QUERY ID: (FStar.TSet.mem_union, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.TSet.intersect (Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Tm_abs_a10e87685c408c6e8551db42bd45217e (Term Universe Term Term) Term)
; Equation for FStar.TSet.intersect
;;; Fact-ids: Name FStar.TSet.intersect; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(32,4-32,13); use=FStar.TSet.fst(32,4-32,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.TSet.intersect @u0 @x1 @x2 @x3)
     (FStar.FunctionalExtensionality.on_domain
      @u0
      U_zero
      @x1
      (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x1 @u0)
      (Tm_abs_a10e87685c408c6e8551db42bd45217e @x1 @u0 @x2 @x3)))
    :pattern ((FStar.TSet.intersect @u0 @x1 @x2 @x3))
    :qid equation_FStar.TSet.intersect))
  :named equation_FStar.TSet.intersect))
; interpretation_Tm_abs_a10e87685c408c6e8551db42bd45217e
;;; Fact-ids: Name FStar.TSet.intersect; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(32,63-32,75); use=FStar.TSet.fst(32,63-32,75)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_a10e87685c408c6e8551db42bd45217e @x1 @u2 @x3 @x4) @x0)
     (Prims.l_and (ApplyTT @x3 @x0) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_a10e87685c408c6e8551db42bd45217e @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_a10e87685c408c6e8551db42bd45217e))
  :named interpretation_Tm_abs_a10e87685c408c6e8551db42bd45217e))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; free var typing
;;; Fact-ids: Name FStar.TSet.intersect; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(32,4-32,13); use=FStar.TSet.fst(32,4-32,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.TSet.set @u0 @x1))
      (HasType @x3 (FStar.TSet.set @u0 @x1)))
     (HasType (FStar.TSet.intersect @u0 @x1 @x2 @x3) (FStar.TSet.set @u0 @x1)))
    :pattern ((FStar.TSet.intersect @u0 @x1 @x2 @x3))
    :qid typing_FStar.TSet.intersect))
  :named typing_FStar.TSet.intersect))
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
; typing_Tm_abs_a10e87685c408c6e8551db42bd45217e
;;; Fact-ids: Name FStar.TSet.intersect; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(32,63-32,75); use=FStar.TSet.fst(32,63-32,75)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a10e87685c408c6e8551db42bd45217e @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a10e87685c408c6e8551db42bd45217e @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_a10e87685c408c6e8551db42bd45217e))
  :named typing_Tm_abs_a10e87685c408c6e8551db42bd45217e))
(push) ;; push{1
; universe local constant
(declare-fun uu___91 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type) (_: _) (_: FStar.TSet.set _) (_: FStar.TSet.set _).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.TSet.mem _ (FStar.TSet.intersect _ _) == FStar.TSet.mem _ _ /\ FStar.TSet.mem _ _ ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mem_intersect’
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
       (HasType @x0 (Tm_type uu___91))
       (HasType @x1 @x0)
       (HasType @x2 (FStar.TSet.set uu___91 @x0))
       (HasType @x3 (FStar.TSet.set uu___91 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.TSet.fst(39,30-39,32)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.TSet.fsti(60,12-60,63); use=FStar.TSet.fst(39,30-39,32)
              (or
               label_2
               ;; def=FStar.TSet.fsti(60,12-60,63); use=FStar.TSet.fst(39,30-39,32)
               (=
                (FStar.TSet.mem uu___91 @x0 @x1 (FStar.TSet.intersect uu___91 @x0 @x2 @x3))
                (Prims.l_and
                 (FStar.TSet.mem uu___91 @x0 @x1 @x2)
                 (FStar.TSet.mem uu___91 @x0 @x1 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(39,30-39,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(39,30-39,32)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(39,30-39,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(39,30-39,32)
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

; QUERY ID: (FStar.TSet.mem_intersect, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.TSet.complement (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_not (Term) Term)
(declare-fun Tm_abs_c9e1002c3f26ea3012743a85cb834c16 (Term Universe Term) Term)
; Equation for FStar.TSet.complement
;;; Fact-ids: Name FStar.TSet.complement; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(33,4-33,14); use=FStar.TSet.fst(33,4-33,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.TSet.complement @u0 @x1 @x2)
     (FStar.FunctionalExtensionality.on_domain
      @u0
      U_zero
      @x1
      (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x1 @u0)
      (Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x1 @u0 @x2)))
    :pattern ((FStar.TSet.complement @u0 @x1 @x2))
    :qid equation_FStar.TSet.complement))
  :named equation_FStar.TSet.complement))
; Equation for Prims.l_not
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (= (Prims.l_not @x0) (Prims.l_imp @x0 Prims.l_False))
    :pattern ((Prims.l_not @x0))
    :qid equation_Prims.l_not))
  :named equation_Prims.l_not))
; interpretation_Tm_abs_c9e1002c3f26ea3012743a85cb834c16
;;; Fact-ids: Name FStar.TSet.complement; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(33,63-33,70); use=FStar.TSet.fst(33,63-33,70)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x1 @u2 @x3) @x0)
     (Prims.l_not (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_c9e1002c3f26ea3012743a85cb834c16))
  :named interpretation_Tm_abs_c9e1002c3f26ea3012743a85cb834c16))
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
; free var typing
;;; Fact-ids: Name FStar.TSet.complement; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(33,4-33,14); use=FStar.TSet.fst(33,4-33,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.TSet.set @u0 @x1)))
     (HasType (FStar.TSet.complement @u0 @x1 @x2) (FStar.TSet.set @u0 @x1)))
    :pattern ((FStar.TSet.complement @u0 @x1 @x2))
    :qid typing_FStar.TSet.complement))
  :named typing_FStar.TSet.complement))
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
; typing_Tm_abs_c9e1002c3f26ea3012743a85cb834c16
;;; Fact-ids: Name FStar.TSet.complement; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(33,63-33,70); use=FStar.TSet.fst(33,63-33,70)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x0 @u1 @x2))
    :qid typing_Tm_abs_c9e1002c3f26ea3012743a85cb834c16))
  :named typing_Tm_abs_c9e1002c3f26ea3012743a85cb834c16))
(push) ;; push{1
; universe local constant
(declare-fun uu___74 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type) (_: _) (_: FStar.TSet.set _).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.TSet.mem _ (FStar.TSet.complement _) == ~(FStar.TSet.mem _ _) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mem_complement’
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
       (HasType @x0 (Tm_type uu___74))
       (HasType @x1 @x0)
       (HasType @x2 (FStar.TSet.set uu___74 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.TSet.fst(40,30-40,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.TSet.fsti(65,12-65,48); use=FStar.TSet.fst(40,30-40,32)
              (or
               label_2
               ;; def=FStar.TSet.fsti(65,12-65,48); use=FStar.TSet.fst(40,30-40,32)
               (=
                (FStar.TSet.mem uu___74 @x0 @x1 (FStar.TSet.complement uu___74 @x0 @x2))
                (Prims.l_not (FStar.TSet.mem uu___74 @x0 @x1 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(40,30-40,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(40,30-40,32)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(40,30-40,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(40,30-40,32)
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

; QUERY ID: (FStar.TSet.mem_complement, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.TSet.subset (Universe Term Term Term) Term)
(declare-fun Tm_abs_c720be3bf7b00868576fdf5610d8d34e (Term Universe Term Term) Term)
; Equation for FStar.TSet.subset
;;; Fact-ids: Name FStar.TSet.subset; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fsti(40,4-40,10); use=FStar.TSet.fsti(40,4-40,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.TSet.subset @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_c720be3bf7b00868576fdf5610d8d34e @x1 @u0 @x2 @x3)))
    :pattern ((FStar.TSet.subset @u0 @x1 @x2 @x3))
    :qid defn_equation_FStar.TSet.subset))
  :named defn_equation_FStar.TSet.subset))
; Equation for FStar.TSet.subset
;;; Fact-ids: Name FStar.TSet.subset; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fsti(40,4-40,10); use=FStar.TSet.fsti(40,4-40,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (FStar.TSet.subset @u0 @x1 @x2 @x3))
     ;; def=FStar.TSet.fsti(40,52-40,83); use=FStar.TSet.fsti(40,52-40,83)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.TSet.fsti(40,62-40,70); use=FStar.TSet.fsti(40,62-40,70)
         (Valid
          ;; def=FStar.TSet.fsti(40,62-40,70); use=FStar.TSet.fsti(40,62-40,70)
          (FStar.TSet.mem @u0 @x1 @x4 @x2)))
        ;; def=FStar.TSet.fsti(40,75-40,83); use=FStar.TSet.fsti(40,75-40,83)
        (Valid
         ;; def=FStar.TSet.fsti(40,75-40,83); use=FStar.TSet.fsti(40,75-40,83)
         (FStar.TSet.mem @u0 @x1 @x4 @x3)))
       :qid equation_FStar.TSet.subset.1)))
    :pattern ((FStar.TSet.subset @u0 @x1 @x2 @x3))
    :qid equation_FStar.TSet.subset))
  :named equation_FStar.TSet.subset))
; interpretation_Tm_abs_c720be3bf7b00868576fdf5610d8d34e
;;; Fact-ids: Name FStar.TSet.subset; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fsti(40,52-40,83); use=FStar.TSet.fsti(40,52-40,83)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_c720be3bf7b00868576fdf5610d8d34e @x1 @u2 @x3 @x4) @x0)
     (Prims.l_imp (FStar.TSet.mem @u2 @x1 @x0 @x3) (FStar.TSet.mem @u2 @x1 @x0 @x4)))
    :pattern ((ApplyTT (Tm_abs_c720be3bf7b00868576fdf5610d8d34e @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_c720be3bf7b00868576fdf5610d8d34e))
  :named interpretation_Tm_abs_c720be3bf7b00868576fdf5610d8d34e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.TSet.subset; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fsti(40,52-40,83); use=FStar.TSet.fsti(40,52-40,83)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_c720be3bf7b00868576fdf5610d8d34e @x1 @u0 @x2 @x3)))
     ;; def=FStar.TSet.fsti(40,52-40,83); use=FStar.TSet.fsti(40,52-40,83)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.TSet.fsti(40,62-40,70); use=FStar.TSet.fsti(40,62-40,70)
         (Valid
          ;; def=FStar.TSet.fsti(40,62-40,70); use=FStar.TSet.fsti(40,62-40,70)
          (FStar.TSet.mem @u0 @x1 @x4 @x2)))
        ;; def=FStar.TSet.fsti(40,75-40,83); use=FStar.TSet.fsti(40,75-40,83)
        (Valid
         ;; def=FStar.TSet.fsti(40,75-40,83); use=FStar.TSet.fsti(40,75-40,83)
         (FStar.TSet.mem @u0 @x1 @x4 @x3)))
       :qid l_quant_interp_c5a7970875991f2839aace7b4ea57a09.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_c720be3bf7b00868576fdf5610d8d34e @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_c5a7970875991f2839aace7b4ea57a09))
  :named l_quant_interp_c5a7970875991f2839aace7b4ea57a09))
; free var typing
;;; Fact-ids: Name FStar.TSet.subset; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fsti(40,4-40,10); use=FStar.TSet.fsti(40,4-40,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.TSet.set @u0 @x1))
      (HasType @x3 (FStar.TSet.set @u0 @x1)))
     (HasType (FStar.TSet.subset @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.TSet.subset @u0 @x1 @x2 @x3))
    :qid typing_FStar.TSet.subset))
  :named typing_FStar.TSet.subset))
; typing_Tm_abs_c720be3bf7b00868576fdf5610d8d34e
;;; Fact-ids: Name FStar.TSet.subset; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fsti(40,52-40,83); use=FStar.TSet.fsti(40,52-40,83)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_c720be3bf7b00868576fdf5610d8d34e @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_c720be3bf7b00868576fdf5610d8d34e @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_c720be3bf7b00868576fdf5610d8d34e))
  :named typing_Tm_abs_c720be3bf7b00868576fdf5610d8d34e))
(push) ;; push{1
; universe local constant
(declare-fun uu___78 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type) (_: FStar.TSet.set _) (_: FStar.TSet.set _).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (x: _). FStar.TSet.mem x _ ==> FStar.TSet.mem x _) /\
;     (forall (pure_result: Prims.unit). FStar.TSet.subset _ _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mem_subset’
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
       (HasType @x0 (Tm_type uu___78))
       (HasType @x1 (FStar.TSet.set uu___78 @x0))
       (HasType @x2 (FStar.TSet.set uu___78 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.TSet.fsti(69,13-69,46); use=FStar.TSet.fst(41,30-41,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 @x0)
              ;; def=FStar.TSet.fsti(69,24-69,32); use=FStar.TSet.fst(41,30-41,32)
              (Valid
               ;; def=FStar.TSet.fsti(69,24-69,32); use=FStar.TSet.fst(41,30-41,32)
               (FStar.TSet.mem uu___78 @x0 @x4 @x1)))
             ;; def=FStar.TSet.fsti(69,37-69,45); use=FStar.TSet.fst(41,30-41,32)
             (Valid
              ;; def=FStar.TSet.fsti(69,37-69,45); use=FStar.TSet.fst(41,30-41,32)
              (FStar.TSet.mem uu___78 @x0 @x4 @x2)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.TSet.fst(41,30-41,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.TSet.fsti(70,12-70,26); use=FStar.TSet.fst(41,30-41,32)
              (or
               label_2
               ;; def=FStar.TSet.fsti(70,12-70,26); use=FStar.TSet.fst(41,30-41,32)
               (Valid
                ;; def=FStar.TSet.fsti(70,12-70,26); use=FStar.TSet.fst(41,30-41,32)
                (FStar.TSet.subset uu___78 @x0 @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(41,30-41,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(41,30-41,32)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(41,30-41,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(41,30-41,32)
               (ApplyTT @x3 @x4)))
            :qid @query.3)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x3 @x4)))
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

; QUERY ID: (FStar.TSet.mem_subset, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.TSet.mem_subset
;;; Fact-ids: Name FStar.TSet.mem_subset; Namespace FStar.TSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.TSet.set @u0 @x1))
      (HasType @x3 (FStar.TSet.set @u0 @x1))
      ;; def=FStar.TSet.fsti(69,13-69,46); use=FStar.TSet.fst(41,4-41,14)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          ;; def=FStar.TSet.fsti(69,24-69,32); use=FStar.TSet.fst(41,4-41,14)
          (Valid
           ;; def=FStar.TSet.fsti(69,24-69,32); use=FStar.TSet.fst(41,4-41,14)
           (FStar.TSet.mem @u0 @x1 @x4 @x2)))
         ;; def=FStar.TSet.fsti(69,37-69,45); use=FStar.TSet.fst(41,4-41,14)
         (Valid
          ;; def=FStar.TSet.fsti(69,37-69,45); use=FStar.TSet.fst(41,4-41,14)
          (FStar.TSet.mem @u0 @x1 @x4 @x3)))
        :qid lemma_FStar.TSet.mem_subset.1)))
     ;; def=FStar.TSet.fsti(70,12-70,26); use=FStar.TSet.fst(41,4-41,14)
     (Valid
      ;; def=FStar.TSet.fsti(70,12-70,26); use=FStar.TSet.fst(41,4-41,14)
      (FStar.TSet.subset @u0 @x1 @x2 @x3)))
    :pattern ((FStar.TSet.subset @u0 @x1 @x2 @x3))
    :qid lemma_FStar.TSet.mem_subset))
  :named lemma_FStar.TSet.mem_subset))
(push) ;; push{1
; universe local constant
(declare-fun uu___77 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type) (_: FStar.TSet.set _) (_: FStar.TSet.set _).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.TSet.subset _ _ /\
;     (forall (pure_result: Prims.unit).
;         (forall (x: _). FStar.TSet.mem x _ ==> FStar.TSet.mem x _) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let subset_mem’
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
       (HasType @x0 (Tm_type uu___77))
       (HasType @x1 (FStar.TSet.set uu___77 @x0))
       (HasType @x2 (FStar.TSet.set uu___77 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.TSet.fsti(74,13-74,27); use=FStar.TSet.fst(42,30-42,32)
          (Valid
           ;; def=FStar.TSet.fsti(74,13-74,27); use=FStar.TSet.fst(42,30-42,32)
           (FStar.TSet.subset uu___77 @x0 @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.TSet.fst(42,30-42,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.TSet.fsti(75,12-75,45); use=FStar.TSet.fst(42,30-42,32)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 @x0)
                  ;; def=FStar.TSet.fsti(75,23-75,31); use=FStar.TSet.fst(42,30-42,32)
                  (Valid
                   ;; def=FStar.TSet.fsti(75,23-75,31); use=FStar.TSet.fst(42,30-42,32)
                   (FStar.TSet.mem uu___77 @x0 @x5 @x1)))
                 ;; def=FStar.TSet.fsti(75,36-75,44); use=FStar.TSet.fst(42,30-42,32)
                 (or
                  label_2
                  ;; def=FStar.TSet.fsti(75,36-75,44); use=FStar.TSet.fst(42,30-42,32)
                  (Valid
                   ;; def=FStar.TSet.fsti(75,36-75,44); use=FStar.TSet.fst(42,30-42,32)
                   (FStar.TSet.mem uu___77 @x0 @x5 @x2))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(42,30-42,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(42,30-42,32)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(42,30-42,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(42,30-42,32)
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

; QUERY ID: (FStar.TSet.subset_mem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.TSet.intension (Universe Term Term) Term)
; Equation for FStar.TSet.intension
;;; Fact-ids: Name FStar.TSet.intension; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(34,4-34,13); use=FStar.TSet.fst(34,4-34,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.TSet.intension @u0 @x1 @x2)
     (FStar.FunctionalExtensionality.on_domain
      @u0
      U_zero
      @x1
      (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x1 @u0)
      @x2))
    :pattern ((FStar.TSet.intension @u0 @x1 @x2))
    :qid equation_FStar.TSet.intension))
  :named equation_FStar.TSet.intension))
; free var typing
;;; Fact-ids: Name FStar.TSet.intension; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(34,4-34,13); use=FStar.TSet.fst(34,4-34,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
     (HasType (FStar.TSet.intension @u0 @x1 @x2) (FStar.TSet.set @u0 @x1)))
    :pattern ((FStar.TSet.intension @u0 @x1 @x2))
    :qid typing_FStar.TSet.intension))
  :named typing_FStar.TSet.intension))
(push) ;; push{1
; universe local constant
(declare-fun uu___80 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (_: Type) (_: _) (_: (_: _ -> Prims.prop)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.TSet.mem _ (FStar.TSet.intension _) == _ _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mem_intension’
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
       (HasType @x0 (Tm_type uu___80))
       (HasType @x1 @x0)
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___80)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.TSet.fst(43,30-43,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.TSet.fsti(80,11-80,39); use=FStar.TSet.fst(43,30-43,32)
              (or
               label_2
               ;; def=FStar.TSet.fsti(80,11-80,39); use=FStar.TSet.fst(43,30-43,32)
               (=
                (FStar.TSet.mem uu___80 @x0 @x1 (FStar.TSet.intension uu___80 @x0 @x2))
                (ApplyTT @x2 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(43,30-43,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(43,30-43,32)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(43,30-43,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(43,30-43,32)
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

; QUERY ID: (FStar.TSet.mem_intension, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.TSet.equal (Universe Term Term Term) Term)
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 (Term Universe Term Term) Term)
; Equation for FStar.TSet.equal
;;; Fact-ids: Name FStar.TSet.equal; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(25,4-25,9); use=FStar.TSet.fst(25,4-25,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.TSet.equal @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u0 @x2 @x3)))
    :pattern ((FStar.TSet.equal @u0 @x1 @x2 @x3))
    :qid defn_equation_FStar.TSet.equal))
  :named defn_equation_FStar.TSet.equal))
; Equation for FStar.TSet.equal
;;; Fact-ids: Name FStar.TSet.equal; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(25,4-25,9); use=FStar.TSet.fst(25,4-25,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (FStar.TSet.equal @u0 @x1 @x2 @x3))
     ;; def=FStar.TSet.fst(25,21-25,45); use=FStar.TSet.fst(25,21-25,45)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=FStar.TSet.fst(25,31-25,45); use=FStar.TSet.fst(25,31-25,45)
        (iff
         ;; def=FStar.TSet.fst(25,31-25,35); use=FStar.TSet.fst(25,31-25,35)
         (Valid
          ;; def=FStar.TSet.fst(25,31-25,35); use=FStar.TSet.fst(25,31-25,35)
          (ApplyTT @x2 @x4))
         ;; def=FStar.TSet.fst(25,41-25,45); use=FStar.TSet.fst(25,41-25,45)
         (Valid
          ;; def=FStar.TSet.fst(25,41-25,45); use=FStar.TSet.fst(25,41-25,45)
          (ApplyTT @x3 @x4))))
       :qid equation_FStar.TSet.equal.1)))
    :pattern ((FStar.TSet.equal @u0 @x1 @x2 @x3))
    :qid equation_FStar.TSet.equal))
  :named equation_FStar.TSet.equal))
; Equation for Prims.l_iff
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.l_iff @x0 @x1) (Prims.l_and (Prims.l_imp @x0 @x1) (Prims.l_imp @x1 @x0)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid equation_Prims.l_iff))
  :named equation_Prims.l_iff))
; interpretation_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09
;;; Fact-ids: Name FStar.TSet.equal; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(25,21-25,45); use=FStar.TSet.fst(25,21-25,45)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_iff (ApplyTT @x3 @x0) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09))
  :named interpretation_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09))
; <==> interpretation
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (iff (Valid @x0) (Valid @x1)) (Valid (Prims.l_iff @x0 @x1)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid l_iff-interp))
  :named l_iff-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.TSet.equal; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(25,21-25,45); use=FStar.TSet.fst(25,21-25,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u0 @x2 @x3)))
     ;; def=FStar.TSet.fst(25,21-25,45); use=FStar.TSet.fst(25,21-25,45)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=FStar.TSet.fst(25,31-25,45); use=FStar.TSet.fst(25,31-25,45)
        (iff
         ;; def=FStar.TSet.fst(25,31-25,35); use=FStar.TSet.fst(25,31-25,35)
         (Valid
          ;; def=FStar.TSet.fst(25,31-25,35); use=FStar.TSet.fst(25,31-25,35)
          (ApplyTT @x2 @x4))
         ;; def=FStar.TSet.fst(25,41-25,45); use=FStar.TSet.fst(25,41-25,45)
         (Valid
          ;; def=FStar.TSet.fst(25,41-25,45); use=FStar.TSet.fst(25,41-25,45)
          (ApplyTT @x3 @x4))))
       :qid l_quant_interp_84ae0c5d4045d5439eee2f7d25cc0de3.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_84ae0c5d4045d5439eee2f7d25cc0de3))
  :named l_quant_interp_84ae0c5d4045d5439eee2f7d25cc0de3))
; free var typing
;;; Fact-ids: Name FStar.TSet.equal; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(25,4-25,9); use=FStar.TSet.fst(25,4-25,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.TSet.set @u0 @x1))
      (HasType @x3 (FStar.TSet.set @u0 @x1)))
     (HasType (FStar.TSet.equal @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.TSet.equal @u0 @x1 @x2 @x3))
    :qid typing_FStar.TSet.equal))
  :named typing_FStar.TSet.equal))
; free var typing
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
     (HasType (Prims.l_iff @x0 @x1) Prims.prop))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid typing_Prims.l_iff))
  :named typing_Prims.l_iff))
; typing_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09
;;; Fact-ids: Name FStar.TSet.equal; Namespace FStar.TSet
(assert
 (! ;; def=FStar.TSet.fst(25,21-25,45); use=FStar.TSet.fst(25,21-25,45)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09))
  :named typing_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09))
(push) ;; push{1
; universe local constant
(declare-fun uu___78 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type) (_: FStar.TSet.set _) (_: FStar.TSet.set _).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (x: _). FStar.TSet.mem x _ <==> FStar.TSet.mem x _) /\
;     (forall (pure_result: Prims.unit). FStar.TSet.equal _ _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_equal_intro’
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
       (HasType @x0 (Tm_type uu___78))
       (HasType @x1 (FStar.TSet.set uu___78 @x0))
       (HasType @x2 (FStar.TSet.set uu___78 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.TSet.fsti(86,15-86,49); use=FStar.TSet.fst(45,33-45,35)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 @x0)
             ;; def=FStar.TSet.fsti(86,26-86,48); use=FStar.TSet.fst(45,33-45,35)
             (iff
              ;; def=FStar.TSet.fsti(86,26-86,34); use=FStar.TSet.fst(45,33-45,35)
              (Valid
               ;; def=FStar.TSet.fsti(86,26-86,34); use=FStar.TSet.fst(45,33-45,35)
               (FStar.TSet.mem uu___78 @x0 @x4 @x1))
              ;; def=FStar.TSet.fsti(86,40-86,48); use=FStar.TSet.fst(45,33-45,35)
              (Valid
               ;; def=FStar.TSet.fsti(86,40-86,48); use=FStar.TSet.fst(45,33-45,35)
               (FStar.TSet.mem uu___78 @x0 @x4 @x2))))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.TSet.fst(45,33-45,35)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.TSet.fsti(87,13-87,26); use=FStar.TSet.fst(45,33-45,35)
              (or
               label_2
               ;; def=FStar.TSet.fsti(87,13-87,26); use=FStar.TSet.fst(45,33-45,35)
               (Valid
                ;; def=FStar.TSet.fsti(87,13-87,26); use=FStar.TSet.fst(45,33-45,35)
                (FStar.TSet.equal uu___78 @x0 @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(45,33-45,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(45,33-45,35)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(45,33-45,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.TSet.fst(45,33-45,35)
               (ApplyTT @x3 @x4)))
            :qid @query.3)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x3 @x4)))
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

; QUERY ID: (FStar.TSet.lemma_equal_intro, 1)
; STATUS: unsat
