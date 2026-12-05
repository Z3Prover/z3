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

(declare-fun FStar.FunctionalExtensionality.feq_g (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.is_restricted_g (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain_g (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.restricted_g_t (Universe Universe Term Term) Term)
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_88b5d161d00ccbbe2b3ad3b29d4c4844 (Term Universe) Term)
(declare-fun Tm_abs_9e661ce701a837c7ef128a6021684e90 (Term Universe) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
; _: a -> Type0
(declare-fun Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f (Term Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; x: a -> Prims.GTot bool
(declare-fun Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 (Term Universe) Term)
; x: a -> Prims.GTot (b x)
(declare-fun Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 (Term Term Universe Universe) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_ec04e6a548da79d758aec6665a0b0657 (Universe Universe Term Term) Term)
; interpretation_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(139,13-139,59); use=FStar.FunctionalExtensionality.fsti(139,44-139,59)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x1 @x2 @u3 @u4))
     ;; def=FStar.FunctionalExtensionality.fsti(139,13-139,59); use=FStar.FunctionalExtensionality.fsti(139,44-139,59)
     (forall ((@x5 Term))
      (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (ApplyTT @x2 @x5)))
       :pattern ((ApplyTT @x0 @x5))
       :qid
        FStar.FunctionalExtensionality_interpretation_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x1 @x2 @u3 @u4)))
    :qid
     FStar.FunctionalExtensionality_interpretation_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44))
  :named
   FStar.FunctionalExtensionality_interpretation_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44))
; interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(23,9-23,10); use=FStar.GhostSet.fst(23,33-23,49)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x1 @u2))
     (and
      ;; def=FStar.GhostSet.fst(23,9-23,10); use=FStar.GhostSet.fst(23,33-23,49)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.GhostSet_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x1 @u2)))
    :qid FStar.GhostSet_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
  :named FStar.GhostSet_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
; interpretation_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5
;;; Fact-ids: Name FStar.GhostSet.empty; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(31,11-31,12); use=FStar.GhostSet.fst(31,36-31,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x1 @u2))
     ;; def=FStar.GhostSet.fst(31,11-31,12); use=FStar.GhostSet.fst(31,36-31,37)
     (forall ((@x3 Term))
      (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.bool))
       :pattern ((ApplyTT @x0 @x3))
       :qid FStar.GhostSet_interpretation_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x1 @u2)))
    :qid FStar.GhostSet_interpretation_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5))
  :named FStar.GhostSet_interpretation_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5))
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
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.FunctionalExtensionality.feq_g
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(146,4-146,9); use=FStar.FunctionalExtensionality.fsti(146,4-146,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x2 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x2 @u0 @u1 @x3 @x4 @x5)))
    :pattern ((FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.FunctionalExtensionality.feq_g))
  :named defn_equation_FStar.FunctionalExtensionality.feq_g))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.FunctionalExtensionality.feq_g
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(146,4-146,9); use=FStar.FunctionalExtensionality.fsti(146,4-146,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=FStar.FunctionalExtensionality.fsti(147,2-147,46); use=FStar.FunctionalExtensionality.fsti(147,2-147,46)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x2)
        ;; def=FStar.FunctionalExtensionality.fsti(147,36-147,46); use=FStar.FunctionalExtensionality.fsti(147,36-147,46)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 @x6)))
       :pattern ((ApplyTT @x4 @x6))
       :pattern ((ApplyTT @x5 @x6))
       :qid equation_FStar.FunctionalExtensionality.feq_g.1)))
    :pattern ((FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.FunctionalExtensionality.feq_g))
  :named equation_FStar.FunctionalExtensionality.feq_g))
; Equation for FStar.FunctionalExtensionality.is_restricted_g
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(162,4-162,19); use=FStar.FunctionalExtensionality.fsti(162,4-162,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.FunctionalExtensionality.is_restricted_g @u0 @u1 @x2 @x3 @x4)
     (Prims.eq2
      (U_max @u1 @u0)
      (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)
      (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4)
      @x4))
    :pattern ((FStar.FunctionalExtensionality.is_restricted_g @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.FunctionalExtensionality.is_restricted_g))
  :named equation_FStar.FunctionalExtensionality.is_restricted_g))
; Equation for FStar.FunctionalExtensionality.restricted_g_t
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_g_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(165,4-165,18); use=FStar.FunctionalExtensionality.fsti(165,4-165,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FunctionalExtensionality.restricted_g_t @u0 @u1 @x2 @x3)
     (Tm_refine_ec04e6a548da79d758aec6665a0b0657 @u0 @u1 @x2 @x3))
    :pattern ((FStar.FunctionalExtensionality.restricted_g_t @u0 @u1 @x2 @x3))
    :qid equation_FStar.FunctionalExtensionality.restricted_g_t))
  :named equation_FStar.FunctionalExtensionality.restricted_g_t))
; Equation for FStar.GhostSet.empty
;;; Fact-ids: Name FStar.GhostSet.empty; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(31,4-31,9); use=FStar.GhostSet.fst(31,4-31,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.GhostSet.empty @u0 @x1)
     (FStar.FunctionalExtensionality.on_domain_g
      @u0
      U_zero
      @x1
      (Tm_abs_9e661ce701a837c7ef128a6021684e90 @x1 @u0)
      (Tm_abs_88b5d161d00ccbbe2b3ad3b29d4c4844 @x1 @u0)))
    :pattern ((FStar.GhostSet.empty @u0 @x1))
    :qid equation_FStar.GhostSet.empty))
  :named equation_FStar.GhostSet.empty))
; Equation for FStar.GhostSet.mem
;;; Fact-ids: Name FStar.GhostSet.mem; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(28,4-28,7); use=FStar.GhostSet.fst(28,4-28,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.GhostSet.mem @u0 @x1 @x2 @x3) (ApplyTT @x3 @x2))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 @x3))
    :qid equation_FStar.GhostSet.mem))
  :named equation_FStar.GhostSet.mem))
; Equation for FStar.GhostSet.set
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(23,4-23,7); use=FStar.GhostSet.fst(23,4-23,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.GhostSet.set @u0 @x1)
     (FStar.FunctionalExtensionality.restricted_g_t
      @u0
      U_zero
      @x1
      (Tm_abs_9e661ce701a837c7ef128a6021684e90 @x1 @u0)))
    :pattern ((FStar.GhostSet.set @u0 @x1))
    :qid equation_FStar.GhostSet.set))
  :named equation_FStar.GhostSet.set))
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
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
; haseq for Tm_refine_ec04e6a548da79d758aec6665a0b0657
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_g_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(165,48-165,84); use=FStar.FunctionalExtensionality.fsti(165,48-165,84)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_refine_ec04e6a548da79d758aec6665a0b0657 @u0 @u1 @x2 @x3)))
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u1 @u0) (Tm_refine_ec04e6a548da79d758aec6665a0b0657 @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_ec04e6a548da79d758aec6665a0b0657))
  :named haseqTm_refine_ec04e6a548da79d758aec6665a0b0657))
; interpretation_Tm_abs_88b5d161d00ccbbe2b3ad3b29d4c4844
;;; Fact-ids: Name FStar.GhostSet.empty; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(31,48-31,53); use=FStar.GhostSet.fst(31,48-31,53)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (= (ApplyTT (Tm_abs_88b5d161d00ccbbe2b3ad3b29d4c4844 @x1 @u2) @x0) (BoxBool false))
    :pattern ((ApplyTT (Tm_abs_88b5d161d00ccbbe2b3ad3b29d4c4844 @x1 @u2) @x0))
    :qid interpretation_Tm_abs_88b5d161d00ccbbe2b3ad3b29d4c4844))
  :named interpretation_Tm_abs_88b5d161d00ccbbe2b3ad3b29d4c4844))
; interpretation_Tm_abs_9e661ce701a837c7ef128a6021684e90
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(23,60-23,64); use=FStar.GhostSet.fst(23,60-23,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (= (ApplyTT (Tm_abs_9e661ce701a837c7ef128a6021684e90 @x1 @u2) @x0) Prims.bool)
    :pattern ((ApplyTT (Tm_abs_9e661ce701a837c7ef128a6021684e90 @x1 @u2) @x0))
    :qid interpretation_Tm_abs_9e661ce701a837c7ef128a6021684e90))
  :named interpretation_Tm_abs_9e661ce701a837c7ef128a6021684e90))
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
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(23,9-23,10); use=FStar.GhostSet.fst(23,33-23,49)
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
; kinding_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5
;;; Fact-ids: Name FStar.GhostSet.empty; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(31,11-31,12); use=FStar.GhostSet.fst(31,36-31,37)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5))
  :named kinding_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5))
; kinding_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(139,13-139,59); use=FStar.FunctionalExtensionality.fsti(139,44-139,59)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 @u2 @u3)
     (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 @u2 @u3)
       (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44))
  :named kinding_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44))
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
; Lemma: FStar.FunctionalExtensionality.extensionality_g
;;; Fact-ids: Name FStar.FunctionalExtensionality.extensionality_g; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(189,21-189,78); use=FStar.FunctionalExtensionality.fsti(189,21-189,78)
     (iff
      ;; def=FStar.FunctionalExtensionality.fsti(189,22-189,37); use=FStar.FunctionalExtensionality.fsti(189,22-189,37)
      (Valid
       ;; def=FStar.FunctionalExtensionality.fsti(189,22-189,37); use=FStar.FunctionalExtensionality.fsti(189,22-189,37)
       (FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5))
      ;; def=FStar.FunctionalExtensionality.fsti(189,43-189,77); use=FStar.FunctionalExtensionality.fsti(189,43-189,77)
      (=
       (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4)
       (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x5))))
    :pattern ((FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.FunctionalExtensionality.extensionality_g))
  :named lemma_FStar.FunctionalExtensionality.extensionality_g))
; Lemma: FStar.FunctionalExtensionality.feq_on_domain_g
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_on_domain_g; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(154,12-154,39); use=FStar.FunctionalExtensionality.fsti(154,12-154,39)
     (Valid
      ;; def=FStar.FunctionalExtensionality.fsti(154,12-154,39); use=FStar.FunctionalExtensionality.fsti(154,12-154,39)
      (FStar.FunctionalExtensionality.feq_g
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4)
       @x4)))
    :pattern ((FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4))
    :qid lemma_FStar.FunctionalExtensionality.feq_on_domain_g))
  :named lemma_FStar.FunctionalExtensionality.feq_on_domain_g))
; Lemma: FStar.FunctionalExtensionality.idempotence_on_domain_g
;;; Fact-ids: Name FStar.FunctionalExtensionality.idempotence_on_domain_g; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(158,12-158,64); use=FStar.FunctionalExtensionality.fsti(158,12-158,64)
     (=
      (FStar.FunctionalExtensionality.on_domain_g
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4))
      (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4)))
    :pattern
     ((FStar.FunctionalExtensionality.on_domain_g
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4)))
    :qid lemma_FStar.FunctionalExtensionality.idempotence_on_domain_g))
  :named lemma_FStar.FunctionalExtensionality.idempotence_on_domain_g))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_g_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(165,48-165,84); use=FStar.FunctionalExtensionality.fsti(165,48-165,84)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ec04e6a548da79d758aec6665a0b0657 @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x4 @x5 @u2 @u3))
      ;; def=FStar.FunctionalExtensionality.fsti(165,64-165,83); use=FStar.FunctionalExtensionality.fsti(165,64-165,83)
      (Valid
       ;; def=FStar.FunctionalExtensionality.fsti(165,64-165,83); use=FStar.FunctionalExtensionality.fsti(165,64-165,83)
       (FStar.FunctionalExtensionality.is_restricted_g @u2 @u3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ec04e6a548da79d758aec6665a0b0657 @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ec04e6a548da79d758aec6665a0b0657))
  :named refinement_interpretation_Tm_refine_ec04e6a548da79d758aec6665a0b0657))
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
; refinement kinding
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_g_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(165,48-165,84); use=FStar.FunctionalExtensionality.fsti(165,48-165,84)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_ec04e6a548da79d758aec6665a0b0657 @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_refine_ec04e6a548da79d758aec6665a0b0657 @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u1 @u0))))
    :qid refinement_kinding_Tm_refine_ec04e6a548da79d758aec6665a0b0657))
  :named refinement_kinding_Tm_refine_ec04e6a548da79d758aec6665a0b0657))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(146,4-146,9); use=FStar.FunctionalExtensionality.fsti(146,4-146,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.FunctionalExtensionality.feq_g))
  :named typing_FStar.FunctionalExtensionality.feq_g))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(162,4-162,19); use=FStar.FunctionalExtensionality.fsti(162,4-162,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.is_restricted_g @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.is_restricted_g @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.is_restricted_g))
  :named typing_FStar.FunctionalExtensionality.is_restricted_g))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(150,4-150,15); use=FStar.FunctionalExtensionality.fsti(150,4-150,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)))
     (HasType
      (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4)
      (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)))
    :pattern ((FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.on_domain_g))
  :named typing_FStar.FunctionalExtensionality.on_domain_g))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_g_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(165,4-165,18); use=FStar.FunctionalExtensionality.fsti(165,4-165,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0)))
     (HasType
      (FStar.FunctionalExtensionality.restricted_g_t @u0 @u1 @x2 @x3)
      (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.FunctionalExtensionality.restricted_g_t @u0 @u1 @x2 @x3))
    :qid typing_FStar.FunctionalExtensionality.restricted_g_t))
  :named typing_FStar.FunctionalExtensionality.restricted_g_t))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.empty; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(31,4-31,9); use=FStar.GhostSet.fst(31,4-31,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.GhostSet.empty @u0 @x1) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.empty @u0 @x1))
    :qid typing_FStar.GhostSet.empty))
  :named typing_FStar.GhostSet.empty))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.mem; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(28,4-28,7); use=FStar.GhostSet.fst(28,4-28,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.mem @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.mem))
  :named typing_FStar.GhostSet.mem))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(23,4-23,7); use=FStar.GhostSet.fst(23,4-23,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.GhostSet.set @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.GhostSet.set @u0 @x1))
    :qid typing_FStar.GhostSet.set))
  :named typing_FStar.GhostSet.set))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; typing_Tm_abs_88b5d161d00ccbbe2b3ad3b29d4c4844
;;; Fact-ids: Name FStar.GhostSet.empty; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(31,48-31,53); use=FStar.GhostSet.fst(31,48-31,53)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_88b5d161d00ccbbe2b3ad3b29d4c4844 @x0 @u1)
     (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x0 @u1))
    :pattern ((Tm_abs_88b5d161d00ccbbe2b3ad3b29d4c4844 @x0 @u1))
    :qid typing_Tm_abs_88b5d161d00ccbbe2b3ad3b29d4c4844))
  :named typing_Tm_abs_88b5d161d00ccbbe2b3ad3b29d4c4844))
; typing_Tm_abs_9e661ce701a837c7ef128a6021684e90
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(23,60-23,64); use=FStar.GhostSet.fst(23,60-23,64)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_9e661ce701a837c7ef128a6021684e90 @x0 @u1)
     (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x0 @u1))
    :pattern ((Tm_abs_9e661ce701a837c7ef128a6021684e90 @x0 @u1))
    :qid typing_Tm_abs_9e661ce701a837c7ef128a6021684e90))
  :named typing_Tm_abs_9e661ce701a837c7ef128a6021684e90))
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
(declare-fun uu___59 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Prims.op_Negation (FStar.GhostSet.mem x FStar.GhostSet.empty) ==> p pure_result) ==>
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
      (and (HasType @x0 (Tm_type uu___59)) (HasType @x1 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.GhostSet.fst(40,32-40,34)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              (or
               label_2
               (not
                (BoxBool_proj_0
                 (FStar.GhostSet.mem uu___59 @x0 @x1 (FStar.GhostSet.empty uu___59 @x0))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(40,32-40,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(40,32-40,34)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(40,32-40,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(40,32-40,34)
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

; QUERY ID: (FStar.GhostSet.mem_empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.singleton (Universe Term Term) Term)
(declare-fun Prims.t2b (Term) Term)
(declare-fun Tm_abs_8caaa184b94a972878fd850c6b0b28f8 (Term Universe Term) Term)
(declare-fun Tm_refine_0a072959e7be7be61159772bf968ea07 (Term) Term)
; Equation for FStar.GhostSet.singleton
;;; Fact-ids: Name FStar.GhostSet.singleton; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(32,4-32,13); use=FStar.GhostSet.fst(32,4-32,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.GhostSet.singleton @u0 @x1 @x2)
     (FStar.FunctionalExtensionality.on_domain_g
      @u0
      U_zero
      @x1
      (Tm_abs_9e661ce701a837c7ef128a6021684e90 @x1 @u0)
      (Tm_abs_8caaa184b94a972878fd850c6b0b28f8 @x1 @u0 @x2)))
    :pattern ((FStar.GhostSet.singleton @u0 @x1 @x2))
    :qid equation_FStar.GhostSet.singleton))
  :named equation_FStar.GhostSet.singleton))
; haseq for Tm_refine_0a072959e7be7be61159772bf968ea07
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0))))
    :qid haseqTm_refine_0a072959e7be7be61159772bf968ea07))
  :named haseqTm_refine_0a072959e7be7be61159772bf968ea07))
; interpretation_Tm_abs_8caaa184b94a972878fd850c6b0b28f8
;;; Fact-ids: Name FStar.GhostSet.singleton; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(32,65-32,71); use=FStar.GhostSet.fst(32,65-32,71)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_8caaa184b94a972878fd850c6b0b28f8 @x1 @u2 @x3) @x0)
     (Prims.t2b (Prims.eq2 @u2 @x1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_8caaa184b94a972878fd850c6b0b28f8 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_8caaa184b94a972878fd850c6b0b28f8))
  :named interpretation_Tm_abs_8caaa184b94a972878fd850c6b0b28f8))
; refinement_interpretation
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0a072959e7be7be61159772bf968ea07 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Prims.fst(636,47-636,55); use=Prims.fst(636,47-636,55)
      (iff
       ;; def=Prims.fst(636,38-636,39); use=Prims.fst(636,47-636,48)
       (BoxBool_proj_0 @x1)
       ;; def=Prims.fst(636,21-636,22); use=Prims.fst(636,54-636,55)
       (Valid
        ;; def=Prims.fst(636,21-636,22); use=Prims.fst(636,54-636,55)
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0a072959e7be7be61159772bf968ea07 @x2)))
    :qid refinement_interpretation_Tm_refine_0a072959e7be7be61159772bf968ea07))
  :named refinement_interpretation_Tm_refine_0a072959e7be7be61159772bf968ea07))
; refinement kinding
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
  :named refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.singleton; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(32,4-32,13); use=FStar.GhostSet.fst(32,4-32,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.GhostSet.singleton @u0 @x1 @x2) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.singleton @u0 @x1 @x2))
    :qid typing_FStar.GhostSet.singleton))
  :named typing_FStar.GhostSet.singleton))
; free var typing
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,16-636,19); use=Prims.fst(636,16-636,19)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.prop)
     (HasType (Prims.t2b @x0) (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0)))
    :pattern ((Prims.t2b @x0))
    :qid typing_Prims.t2b))
  :named typing_Prims.t2b))
; typing_Tm_abs_8caaa184b94a972878fd850c6b0b28f8
;;; Fact-ids: Name FStar.GhostSet.singleton; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(32,65-32,71); use=FStar.GhostSet.fst(32,65-32,71)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_8caaa184b94a972878fd850c6b0b28f8 @x0 @u1 @x2)
     (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x0 @u1))
    :pattern ((Tm_abs_8caaa184b94a972878fd850c6b0b28f8 @x0 @u1 @x2))
    :qid typing_Tm_abs_8caaa184b94a972878fd850c6b0b28f8))
  :named typing_Tm_abs_8caaa184b94a972878fd850c6b0b28f8))
(push) ;; push{1
; universe local constant
(declare-fun uu___72 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: a) (y: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (FStar.GhostSet.mem y (FStar.GhostSet.singleton x) <==> x == y) ==> p pure_result) ==>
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
      (and (HasType @x0 (Tm_type uu___72)) (HasType @x1 @x0) (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.GhostSet.fst(41,32-41,34)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.GhostSet.fsti(53,12-53,45); use=FStar.GhostSet.fst(41,32-41,34)
              (or
               label_2
               ;; def=FStar.GhostSet.fsti(53,12-53,45); use=FStar.GhostSet.fst(41,32-41,34)
               (iff
                ;; def=FStar.GhostSet.fsti(53,13-53,32); use=FStar.GhostSet.fst(41,32-41,34)
                (BoxBool_proj_0
                 (FStar.GhostSet.mem uu___72 @x0 @x2 (FStar.GhostSet.singleton uu___72 @x0 @x1)))
                ;; def=FStar.GhostSet.fsti(53,38-53,44); use=FStar.GhostSet.fst(41,32-41,34)
                (= @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(41,32-41,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(41,32-41,34)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(41,32-41,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(41,32-41,34)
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

; QUERY ID: (FStar.GhostSet.mem_singleton, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.union (Universe Term Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Tm_abs_24b066e69eaff7e5bccdc2d1489b6692 (Term Universe Term Term) Term)
; Equation for FStar.GhostSet.union
;;; Fact-ids: Name FStar.GhostSet.union; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(33,4-33,9); use=FStar.GhostSet.fst(33,4-33,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.GhostSet.union @u0 @x1 @x2 @x3)
     (FStar.FunctionalExtensionality.on_domain_g
      @u0
      U_zero
      @x1
      (Tm_abs_9e661ce701a837c7ef128a6021684e90 @x1 @u0)
      (Tm_abs_24b066e69eaff7e5bccdc2d1489b6692 @x1 @u0 @x2 @x3)))
    :pattern ((FStar.GhostSet.union @u0 @x1 @x2 @x3))
    :qid equation_FStar.GhostSet.union))
  :named equation_FStar.GhostSet.union))
; interpretation_Tm_abs_24b066e69eaff7e5bccdc2d1489b6692
;;; Fact-ids: Name FStar.GhostSet.union; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(33,48-33,60); use=FStar.GhostSet.fst(33,48-33,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_24b066e69eaff7e5bccdc2d1489b6692 @x1 @u2 @x3 @x4) @x0)
     (Prims.op_BarBar (ApplyTT @x3 @x0) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_24b066e69eaff7e5bccdc2d1489b6692 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_24b066e69eaff7e5bccdc2d1489b6692))
  :named interpretation_Tm_abs_24b066e69eaff7e5bccdc2d1489b6692))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.union; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(33,4-33,9); use=FStar.GhostSet.fst(33,4-33,9)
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
; typing_Tm_abs_24b066e69eaff7e5bccdc2d1489b6692
;;; Fact-ids: Name FStar.GhostSet.union; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(33,48-33,60); use=FStar.GhostSet.fst(33,48-33,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_24b066e69eaff7e5bccdc2d1489b6692 @x0 @u1 @x2 @x3)
     (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x0 @u1))
    :pattern ((Tm_abs_24b066e69eaff7e5bccdc2d1489b6692 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_24b066e69eaff7e5bccdc2d1489b6692))
  :named typing_Tm_abs_24b066e69eaff7e5bccdc2d1489b6692))
(push) ;; push{1
; universe local constant
(declare-fun uu___91 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: a) (s1: FStar.GhostSet.set a) (s2: FStar.GhostSet.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.GhostSet.mem x (FStar.GhostSet.union s1 s2) =
;         (FStar.GhostSet.mem x s1 || FStar.GhostSet.mem x s2) ==>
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
       (HasType @x2 (FStar.GhostSet.set uu___91 @x0))
       (HasType @x3 (FStar.GhostSet.set uu___91 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.GhostSet.fst(42,32-42,34)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.GhostSet.fsti(58,12-58,58); use=FStar.GhostSet.fst(42,32-42,34)
              (or
               label_2
               ;; def=FStar.GhostSet.fsti(58,12-58,58); use=FStar.GhostSet.fst(42,32-42,34)
               (=
                (FStar.GhostSet.mem uu___91 @x0 @x1 (FStar.GhostSet.union uu___91 @x0 @x2 @x3))
                (Prims.op_BarBar
                 (FStar.GhostSet.mem uu___91 @x0 @x1 @x2)
                 (FStar.GhostSet.mem uu___91 @x0 @x1 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(42,32-42,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(42,32-42,34)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(42,32-42,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(42,32-42,34)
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

; QUERY ID: (FStar.GhostSet.mem_union, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.intersect (Universe Term Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Tm_abs_7f687039b6db8a53c03688c005edf105 (Term Universe Term Term) Term)
; Equation for FStar.GhostSet.intersect
;;; Fact-ids: Name FStar.GhostSet.intersect; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(34,4-34,13); use=FStar.GhostSet.fst(34,4-34,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.GhostSet.intersect @u0 @x1 @x2 @x3)
     (FStar.FunctionalExtensionality.on_domain_g
      @u0
      U_zero
      @x1
      (Tm_abs_9e661ce701a837c7ef128a6021684e90 @x1 @u0)
      (Tm_abs_7f687039b6db8a53c03688c005edf105 @x1 @u0 @x2 @x3)))
    :pattern ((FStar.GhostSet.intersect @u0 @x1 @x2 @x3))
    :qid equation_FStar.GhostSet.intersect))
  :named equation_FStar.GhostSet.intersect))
; interpretation_Tm_abs_7f687039b6db8a53c03688c005edf105
;;; Fact-ids: Name FStar.GhostSet.intersect; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(34,48-34,60); use=FStar.GhostSet.fst(34,48-34,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_7f687039b6db8a53c03688c005edf105 @x1 @u2 @x3 @x4) @x0)
     (Prims.op_AmpAmp (ApplyTT @x3 @x0) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_7f687039b6db8a53c03688c005edf105 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_7f687039b6db8a53c03688c005edf105))
  :named interpretation_Tm_abs_7f687039b6db8a53c03688c005edf105))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.intersect; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(34,4-34,13); use=FStar.GhostSet.fst(34,4-34,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.intersect @u0 @x1 @x2 @x3) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.intersect @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.intersect))
  :named typing_FStar.GhostSet.intersect))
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
; typing_Tm_abs_7f687039b6db8a53c03688c005edf105
;;; Fact-ids: Name FStar.GhostSet.intersect; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(34,48-34,60); use=FStar.GhostSet.fst(34,48-34,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_7f687039b6db8a53c03688c005edf105 @x0 @u1 @x2 @x3)
     (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x0 @u1))
    :pattern ((Tm_abs_7f687039b6db8a53c03688c005edf105 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_7f687039b6db8a53c03688c005edf105))
  :named typing_Tm_abs_7f687039b6db8a53c03688c005edf105))
(push) ;; push{1
; universe local constant
(declare-fun uu___91 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: a) (s1: FStar.GhostSet.set a) (s2: FStar.GhostSet.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.GhostSet.mem x (FStar.GhostSet.intersect s1 s2) =
;         (FStar.GhostSet.mem x s1 && FStar.GhostSet.mem x s2) ==>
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
       (HasType @x2 (FStar.GhostSet.set uu___91 @x0))
       (HasType @x3 (FStar.GhostSet.set uu___91 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.GhostSet.fst(43,32-43,34)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.GhostSet.fsti(63,12-63,62); use=FStar.GhostSet.fst(43,32-43,34)
              (or
               label_2
               ;; def=FStar.GhostSet.fsti(63,12-63,62); use=FStar.GhostSet.fst(43,32-43,34)
               (=
                (FStar.GhostSet.mem uu___91 @x0 @x1 (FStar.GhostSet.intersect uu___91 @x0 @x2 @x3))
                (Prims.op_AmpAmp
                 (FStar.GhostSet.mem uu___91 @x0 @x1 @x2)
                 (FStar.GhostSet.mem uu___91 @x0 @x1 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(43,32-43,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(43,32-43,34)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(43,32-43,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(43,32-43,34)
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

; QUERY ID: (FStar.GhostSet.mem_intersect, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.complement (Universe Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Tm_abs_918c32e93324fbd16ac4275a71161000 (Term Universe Term) Term)
; Equation for FStar.GhostSet.complement
;;; Fact-ids: Name FStar.GhostSet.complement; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(35,4-35,14); use=FStar.GhostSet.fst(35,4-35,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.GhostSet.complement @u0 @x1 @x2)
     (FStar.FunctionalExtensionality.on_domain_g
      @u0
      U_zero
      @x1
      (Tm_abs_9e661ce701a837c7ef128a6021684e90 @x1 @u0)
      (Tm_abs_918c32e93324fbd16ac4275a71161000 @x1 @u0 @x2)))
    :pattern ((FStar.GhostSet.complement @u0 @x1 @x2))
    :qid equation_FStar.GhostSet.complement))
  :named equation_FStar.GhostSet.complement))
; interpretation_Tm_abs_918c32e93324fbd16ac4275a71161000
;;; Fact-ids: Name FStar.GhostSet.complement; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(35,49-35,58); use=FStar.GhostSet.fst(35,49-35,58)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_918c32e93324fbd16ac4275a71161000 @x1 @u2 @x3) @x0)
     (Prims.op_Negation (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_918c32e93324fbd16ac4275a71161000 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_918c32e93324fbd16ac4275a71161000))
  :named interpretation_Tm_abs_918c32e93324fbd16ac4275a71161000))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.complement; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(35,4-35,14); use=FStar.GhostSet.fst(35,4-35,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.complement @u0 @x1 @x2) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.complement @u0 @x1 @x2))
    :qid typing_FStar.GhostSet.complement))
  :named typing_FStar.GhostSet.complement))
; free var typing
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
; typing_Tm_abs_918c32e93324fbd16ac4275a71161000
;;; Fact-ids: Name FStar.GhostSet.complement; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(35,49-35,58); use=FStar.GhostSet.fst(35,49-35,58)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_918c32e93324fbd16ac4275a71161000 @x0 @u1 @x2)
     (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x0 @u1))
    :pattern ((Tm_abs_918c32e93324fbd16ac4275a71161000 @x0 @u1 @x2))
    :qid typing_Tm_abs_918c32e93324fbd16ac4275a71161000))
  :named typing_Tm_abs_918c32e93324fbd16ac4275a71161000))
(push) ;; push{1
; universe local constant
(declare-fun uu___76 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: a) (s: FStar.GhostSet.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.GhostSet.mem x (FStar.GhostSet.complement s) =
;         Prims.op_Negation (FStar.GhostSet.mem x s) ==>
;         p pure_result) ==>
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
       (HasType @x0 (Tm_type uu___76))
       (HasType @x1 @x0)
       (HasType @x2 (FStar.GhostSet.set uu___76 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.GhostSet.fst(44,32-44,34)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.GhostSet.fsti(68,12-68,50); use=FStar.GhostSet.fst(44,32-44,34)
              (or
               label_2
               ;; def=FStar.GhostSet.fsti(68,12-68,50); use=FStar.GhostSet.fst(44,32-44,34)
               (=
                (FStar.GhostSet.mem uu___76 @x0 @x1 (FStar.GhostSet.complement uu___76 @x0 @x2))
                (Prims.op_Negation (FStar.GhostSet.mem uu___76 @x0 @x1 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(44,32-44,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(44,32-44,34)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(44,32-44,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(44,32-44,34)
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

; QUERY ID: (FStar.GhostSet.mem_complement, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.subset (Universe Term Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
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
(declare-fun uu___78 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (s1: FStar.GhostSet.set a) (s2: FStar.GhostSet.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (x: a). FStar.GhostSet.mem x s1 ==> FStar.GhostSet.mem x s2) /\
;     (forall (pure_result: Prims.unit). FStar.GhostSet.subset s1 s2 ==> p pure_result) ==>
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
       (HasType @x1 (FStar.GhostSet.set uu___78 @x0))
       (HasType @x2 (FStar.GhostSet.set uu___78 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.GhostSet.fsti(72,13-72,46); use=FStar.GhostSet.fst(45,32-45,34)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 @x0)
              ;; def=FStar.GhostSet.fsti(72,24-72,32); use=FStar.GhostSet.fst(45,32-45,34)
              (BoxBool_proj_0 (FStar.GhostSet.mem uu___78 @x0 @x4 @x1)))
             ;; def=FStar.GhostSet.fsti(72,37-72,45); use=FStar.GhostSet.fst(45,32-45,34)
             (BoxBool_proj_0 (FStar.GhostSet.mem uu___78 @x0 @x4 @x2)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.GhostSet.fst(45,32-45,34)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.GhostSet.fsti(73,12-73,26); use=FStar.GhostSet.fst(45,32-45,34)
              (or
               label_2
               ;; def=FStar.GhostSet.fsti(73,12-73,26); use=FStar.GhostSet.fst(45,32-45,34)
               (Valid
                ;; def=FStar.GhostSet.fsti(73,12-73,26); use=FStar.GhostSet.fst(45,32-45,34)
                (FStar.GhostSet.subset uu___78 @x0 @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(45,32-45,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(45,32-45,34)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(45,32-45,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(45,32-45,34)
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

; QUERY ID: (FStar.GhostSet.mem_subset, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.GhostSet.mem_subset
;;; Fact-ids: Name FStar.GhostSet.mem_subset; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(72,13-72,46); use=FStar.GhostSet.fst(45,4-45,14)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          ;; def=FStar.GhostSet.fsti(72,24-72,32); use=FStar.GhostSet.fst(45,4-45,14)
          (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
         ;; def=FStar.GhostSet.fsti(72,37-72,45); use=FStar.GhostSet.fst(45,4-45,14)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
        :qid lemma_FStar.GhostSet.mem_subset.1)))
     ;; def=FStar.GhostSet.fsti(73,12-73,26); use=FStar.GhostSet.fst(45,4-45,14)
     (Valid
      ;; def=FStar.GhostSet.fsti(73,12-73,26); use=FStar.GhostSet.fst(45,4-45,14)
      (FStar.GhostSet.subset @u0 @x1 @x2 @x3)))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.mem_subset))
  :named lemma_FStar.GhostSet.mem_subset))
(push) ;; push{1
; universe local constant
(declare-fun uu___77 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (s1: FStar.GhostSet.set a) (s2: FStar.GhostSet.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.GhostSet.subset s1 s2 /\
;     (forall (pure_result: Prims.unit).
;         (forall (x: a). FStar.GhostSet.mem x s1 ==> FStar.GhostSet.mem x s2) ==> p pure_result) ==>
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
       (HasType @x1 (FStar.GhostSet.set uu___77 @x0))
       (HasType @x2 (FStar.GhostSet.set uu___77 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.GhostSet.fsti(77,13-77,27); use=FStar.GhostSet.fst(46,32-46,34)
          (Valid
           ;; def=FStar.GhostSet.fsti(77,13-77,27); use=FStar.GhostSet.fst(46,32-46,34)
           (FStar.GhostSet.subset uu___77 @x0 @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.GhostSet.fst(46,32-46,34)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.GhostSet.fsti(78,12-78,45); use=FStar.GhostSet.fst(46,32-46,34)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 @x0)
                  ;; def=FStar.GhostSet.fsti(78,23-78,31); use=FStar.GhostSet.fst(46,32-46,34)
                  (BoxBool_proj_0 (FStar.GhostSet.mem uu___77 @x0 @x5 @x1)))
                 ;; def=FStar.GhostSet.fsti(78,36-78,44); use=FStar.GhostSet.fst(46,32-46,34)
                 (or
                  label_2
                  ;; def=FStar.GhostSet.fsti(78,36-78,44); use=FStar.GhostSet.fst(46,32-46,34)
                  (BoxBool_proj_0 (FStar.GhostSet.mem uu___77 @x0 @x5 @x2))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(46,32-46,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(46,32-46,34)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(46,32-46,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(46,32-46,34)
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

; QUERY ID: (FStar.GhostSet.subset_mem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.comprehend (Universe Term Term) Term)
; Equation for FStar.GhostSet.comprehend
;;; Fact-ids: Name FStar.GhostSet.comprehend; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(36,4-36,14); use=FStar.GhostSet.fst(36,4-36,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.GhostSet.comprehend @u0 @x1 @x2)
     (FStar.FunctionalExtensionality.on_domain_g
      @u0
      U_zero
      @x1
      (Tm_abs_9e661ce701a837c7ef128a6021684e90 @x1 @u0)
      @x2))
    :pattern ((FStar.GhostSet.comprehend @u0 @x1 @x2))
    :qid equation_FStar.GhostSet.comprehend))
  :named equation_FStar.GhostSet.comprehend))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.comprehend; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(36,4-36,14); use=FStar.GhostSet.fst(36,4-36,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x1 @u0)))
     (HasType (FStar.GhostSet.comprehend @u0 @x1 @x2) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.comprehend @u0 @x1 @x2))
    :qid typing_FStar.GhostSet.comprehend))
  :named typing_FStar.GhostSet.comprehend))
(push) ;; push{1
; universe local constant
(declare-fun uu___86 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (f: (_: a -> Prims.GTot Prims.bool)) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.GhostSet.mem x (FStar.GhostSet.comprehend f) == f x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let comprehend_mem’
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
       (HasType @x0 (Tm_type uu___86))
       (HasType @x1 (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x0 uu___86))
       (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.GhostSet.fst(47,32-47,34)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.GhostSet.fsti(82,19-82,48); use=FStar.GhostSet.fst(47,32-47,34)
              (or
               label_2
               ;; def=FStar.GhostSet.fsti(82,19-82,48); use=FStar.GhostSet.fst(47,32-47,34)
               (=
                (FStar.GhostSet.mem uu___86 @x0 @x2 (FStar.GhostSet.comprehend uu___86 @x0 @x1))
                (ApplyTT @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(47,32-47,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(47,32-47,34)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(47,32-47,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(47,32-47,34)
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

; QUERY ID: (FStar.GhostSet.comprehend_mem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.of_set (Term Term) Term)
(declare-fun FStar.Set.mem (Term Term Term) Term)
(declare-fun FStar.Set.set (Term) Term)
(declare-fun Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 (Term) Term)
(declare-fun Tm_abs_98d9b84ff38ed45ce9e1d91fdc5502bb (Term Term) Term)
; x: a -> Type0
(declare-fun Tm_arrow_0553650af713612dba0a4f43354e9231 (Term) Term)
; x: a -> Prims.GTot bool
(declare-fun Tm_ghost_arrow_9a34a9deaac3ca72ad48c3ec79b6656c (Term) Term)
; interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231
;;; Fact-ids: Name FStar.GhostSet.of_set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(37,12-37,13); use=FStar.GhostSet.fst(37,27-37,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0553650af713612dba0a4f43354e9231 @x1))
     (and
      ;; def=FStar.GhostSet.fst(37,12-37,13); use=FStar.GhostSet.fst(37,27-37,37)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.GhostSet_interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0553650af713612dba0a4f43354e9231 @x1)))
    :qid FStar.GhostSet_interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231))
  :named FStar.GhostSet_interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231))
; interpretation_Tm_ghost_arrow_9a34a9deaac3ca72ad48c3ec79b6656c
;;; Fact-ids: Name FStar.GhostSet.of_set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(37,12-37,13); use=FStar.GhostSet.fst(37,36-37,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_9a34a9deaac3ca72ad48c3ec79b6656c @x1))
     ;; def=FStar.GhostSet.fst(37,12-37,13); use=FStar.GhostSet.fst(37,36-37,37)
     (forall ((@x2 Term))
      (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.bool))
       :pattern ((ApplyTT @x0 @x2))
       :qid FStar.GhostSet_interpretation_Tm_ghost_arrow_9a34a9deaac3ca72ad48c3ec79b6656c.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_9a34a9deaac3ca72ad48c3ec79b6656c @x1)))
    :qid FStar.GhostSet_interpretation_Tm_ghost_arrow_9a34a9deaac3ca72ad48c3ec79b6656c))
  :named FStar.GhostSet_interpretation_Tm_ghost_arrow_9a34a9deaac3ca72ad48c3ec79b6656c))
; Equation for FStar.GhostSet.of_set
;;; Fact-ids: Name FStar.GhostSet.of_set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(37,4-37,10); use=FStar.GhostSet.fst(37,4-37,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.GhostSet.of_set @x0 @x1)
     (FStar.FunctionalExtensionality.on_domain_g
      U_zero
      U_zero
      @x0
      (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
      (Tm_abs_98d9b84ff38ed45ce9e1d91fdc5502bb @x0 @x1)))
    :pattern ((FStar.GhostSet.of_set @x0 @x1))
    :qid equation_FStar.GhostSet.of_set))
  :named equation_FStar.GhostSet.of_set))
; interpretation_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6
;;; Fact-ids: Name FStar.GhostSet.of_set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.Set.fsti(30,8-30,12); use=FStar.GhostSet.fst(37,52-37,55)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x1) @x0) Prims.bool)
    :pattern ((ApplyTT (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x1) @x0))
    :qid interpretation_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
  :named interpretation_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
; interpretation_Tm_abs_98d9b84ff38ed45ce9e1d91fdc5502bb
;;; Fact-ids: Name FStar.GhostSet.of_set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(37,48-37,59); use=FStar.GhostSet.fst(37,48-37,59)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_98d9b84ff38ed45ce9e1d91fdc5502bb @x1 @x2) @x0) (FStar.Set.mem @x1 @x0 @x2))
    :pattern ((ApplyTT (Tm_abs_98d9b84ff38ed45ce9e1d91fdc5502bb @x1 @x2) @x0))
    :qid interpretation_Tm_abs_98d9b84ff38ed45ce9e1d91fdc5502bb))
  :named interpretation_Tm_abs_98d9b84ff38ed45ce9e1d91fdc5502bb))
; kinding_Tm_arrow_0553650af713612dba0a4f43354e9231
;;; Fact-ids: Name FStar.GhostSet.of_set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(37,12-37,13); use=FStar.GhostSet.fst(37,27-37,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_0553650af713612dba0a4f43354e9231 @x0) (Tm_type (U_succ U_zero)))
    :pattern ((HasType (Tm_arrow_0553650af713612dba0a4f43354e9231 @x0) (Tm_type (U_succ U_zero))))
    :qid kinding_Tm_arrow_0553650af713612dba0a4f43354e9231))
  :named kinding_Tm_arrow_0553650af713612dba0a4f43354e9231))
; kinding_Tm_ghost_arrow_9a34a9deaac3ca72ad48c3ec79b6656c
;;; Fact-ids: Name FStar.GhostSet.of_set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(37,12-37,13); use=FStar.GhostSet.fst(37,36-37,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_ghost_arrow_9a34a9deaac3ca72ad48c3ec79b6656c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_9a34a9deaac3ca72ad48c3ec79b6656c @x0) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_9a34a9deaac3ca72ad48c3ec79b6656c))
  :named kinding_Tm_ghost_arrow_9a34a9deaac3ca72ad48c3ec79b6656c))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.of_set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(37,4-37,10); use=FStar.GhostSet.fst(37,4-37,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.Set.set @x0)))
     (HasType (FStar.GhostSet.of_set @x0 @x1) (FStar.GhostSet.set U_zero @x0)))
    :pattern ((FStar.GhostSet.of_set @x0 @x1))
    :qid typing_FStar.GhostSet.of_set))
  :named typing_FStar.GhostSet.of_set))
; free var typing
;;; Fact-ids: Name FStar.Set.mem; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(29,4-29,7); use=FStar.Set.fsti(29,4-29,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.mem @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Set.mem @x0 @x1 @x2))
    :qid typing_FStar.Set.mem))
  :named typing_FStar.Set.mem))
; free var typing
;;; Fact-ids: Name FStar.Set.set; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(21,4-21,7); use=FStar.Set.fsti(21,4-21,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.Set.set @x0) (Tm_type U_zero)))
    :pattern ((FStar.Set.set @x0))
    :qid typing_FStar.Set.set))
  :named typing_FStar.Set.set))
; typing_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6
;;; Fact-ids: Name FStar.GhostSet.of_set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.Set.fsti(30,8-30,12); use=FStar.GhostSet.fst(37,52-37,55)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
     (Tm_arrow_0553650af713612dba0a4f43354e9231 @x0))
    :pattern ((Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0))
    :qid typing_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
  :named typing_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
; typing_Tm_abs_98d9b84ff38ed45ce9e1d91fdc5502bb
;;; Fact-ids: Name FStar.GhostSet.of_set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(37,48-37,59); use=FStar.GhostSet.fst(37,48-37,59)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_98d9b84ff38ed45ce9e1d91fdc5502bb @x0 @x1)
     (Tm_ghost_arrow_9a34a9deaac3ca72ad48c3ec79b6656c @x0))
    :pattern ((Tm_abs_98d9b84ff38ed45ce9e1d91fdc5502bb @x0 @x1))
    :qid typing_Tm_abs_98d9b84ff38ed45ce9e1d91fdc5502bb))
  :named typing_Tm_abs_98d9b84ff38ed45ce9e1d91fdc5502bb))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.Set.set a) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (FStar.GhostSet.mem x (FStar.GhostSet.of_set f) <==> FStar.Set.mem x f) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mem_of_set’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.Set.set @x0)) (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.GhostSet.fst(48,32-48,34)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.GhostSet.fsti(86,19-86,54); use=FStar.GhostSet.fst(48,32-48,34)
              (or
               label_2
               ;; def=FStar.GhostSet.fsti(86,19-86,54); use=FStar.GhostSet.fst(48,32-48,34)
               (iff
                ;; def=FStar.GhostSet.fsti(86,20-86,36); use=FStar.GhostSet.fst(48,32-48,34)
                (BoxBool_proj_0 (FStar.GhostSet.mem U_zero @x0 @x2 (FStar.GhostSet.of_set @x0 @x1)))
                ;; def=FStar.GhostSet.fsti(86,42-86,53); use=FStar.GhostSet.fst(48,32-48,34)
                (BoxBool_proj_0 (FStar.Set.mem @x0 @x2 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(48,32-48,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(48,32-48,34)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(48,32-48,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(48,32-48,34)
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

; QUERY ID: (FStar.GhostSet.mem_of_set, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.equal (Universe Term Term Term) Term)
; Equation for FStar.GhostSet.equal
;;; Fact-ids: Name FStar.GhostSet.equal; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(25,5-25,10); use=FStar.GhostSet.fst(25,5-25,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.GhostSet.equal @u0 @x1 @x2 @x3)
     (FStar.FunctionalExtensionality.feq_g
      @u0
      U_zero
      @x1
      (Tm_abs_9e661ce701a837c7ef128a6021684e90 @x1 @u0)
      @x2
      @x3))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid equation_FStar.GhostSet.equal))
  :named equation_FStar.GhostSet.equal))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.equal; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fst(25,5-25,10); use=FStar.GhostSet.fst(25,5-25,10)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___80 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (s1: FStar.GhostSet.set a) (s2: FStar.GhostSet.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (x: a). FStar.GhostSet.mem x s1 = FStar.GhostSet.mem x s2) /\
;     (forall (pure_result: Prims.unit). FStar.GhostSet.equal s1 s2 ==> p pure_result) ==>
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
       (HasType @x0 (Tm_type uu___80))
       (HasType @x1 (FStar.GhostSet.set uu___80 @x0))
       (HasType @x2 (FStar.GhostSet.set uu___80 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.GhostSet.fsti(92,15-92,46); use=FStar.GhostSet.fst(51,33-51,35)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 @x0)
             ;; def=FStar.GhostSet.fsti(92,26-92,45); use=FStar.GhostSet.fst(51,33-51,35)
             (= (FStar.GhostSet.mem uu___80 @x0 @x4 @x1) (FStar.GhostSet.mem uu___80 @x0 @x4 @x2)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.GhostSet.fst(51,33-51,35)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.GhostSet.fsti(93,13-93,26); use=FStar.GhostSet.fst(51,33-51,35)
              (or
               label_2
               ;; def=FStar.GhostSet.fsti(93,13-93,26); use=FStar.GhostSet.fst(51,33-51,35)
               (Valid
                ;; def=FStar.GhostSet.fsti(93,13-93,26); use=FStar.GhostSet.fst(51,33-51,35)
                (FStar.GhostSet.equal uu___80 @x0 @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(51,33-51,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(51,33-51,35)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(51,33-51,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(51,33-51,35)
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

; QUERY ID: (FStar.GhostSet.lemma_equal_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.GhostSet.lemma_equal_intro
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_intro; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(92,15-92,46); use=FStar.GhostSet.fst(51,4-51,21)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(92,26-92,45); use=FStar.GhostSet.fst(51,4-51,21)
         (= (FStar.GhostSet.mem @u0 @x1 @x4 @x2) (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
        :qid lemma_FStar.GhostSet.lemma_equal_intro.1)))
     ;; def=FStar.GhostSet.fsti(93,13-93,26); use=FStar.GhostSet.fst(51,4-51,21)
     (Valid
      ;; def=FStar.GhostSet.fsti(93,13-93,26); use=FStar.GhostSet.fst(51,4-51,21)
      (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_intro))
  :named lemma_FStar.GhostSet.lemma_equal_intro))
(push) ;; push{1
; universe local constant
(declare-fun uu___61 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (s1: FStar.GhostSet.set a) (s2: FStar.GhostSet.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.GhostSet.equal s1 s2 /\ (forall (pure_result: Prims.unit). s1 == s2 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_equal_elim’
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
       (HasType @x0 (Tm_type uu___61))
       (HasType @x1 (FStar.GhostSet.set uu___61 @x0))
       (HasType @x2 (FStar.GhostSet.set uu___61 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.GhostSet.fsti(97,14-97,27); use=FStar.GhostSet.fst(52,33-52,35)
          (Valid
           ;; def=FStar.GhostSet.fsti(97,14-97,27); use=FStar.GhostSet.fst(52,33-52,35)
           (FStar.GhostSet.equal uu___61 @x0 @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.GhostSet.fst(52,33-52,35)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.GhostSet.fsti(98,14-98,24); use=FStar.GhostSet.fst(52,33-52,35)
              (or
               label_2
               ;; def=FStar.GhostSet.fsti(98,14-98,24); use=FStar.GhostSet.fst(52,33-52,35)
               (= @x1 @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(52,33-52,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(52,33-52,35)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(52,33-52,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(52,33-52,35)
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

; QUERY ID: (FStar.GhostSet.lemma_equal_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.GhostSet.lemma_equal_elim
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_elim; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(97,14-97,27); use=FStar.GhostSet.fst(52,4-52,20)
      (Valid
       ;; def=FStar.GhostSet.fsti(97,14-97,27); use=FStar.GhostSet.fst(52,4-52,20)
       (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
     ;; def=FStar.GhostSet.fsti(98,14-98,24); use=FStar.GhostSet.fst(52,4-52,20)
     (= @x2 @x3))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_elim))
  :named lemma_FStar.GhostSet.lemma_equal_elim))
(push) ;; push{1
; universe local constant
(declare-fun uu___61 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (s1: FStar.GhostSet.set a) (s2: FStar.GhostSet.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     s1 == s2 /\ (forall (pure_result: Prims.unit). FStar.GhostSet.equal s1 s2 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_equal_refl’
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
       (HasType @x0 (Tm_type uu___61))
       (HasType @x1 (FStar.GhostSet.set uu___61 @x0))
       (HasType @x2 (FStar.GhostSet.set uu___61 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.GhostSet.fsti(102,14-102,24); use=FStar.GhostSet.fst(53,33-53,35)
          (= @x1 @x2)
          ;; def=Prims.fst(409,36-409,97); use=FStar.GhostSet.fst(53,33-53,35)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.GhostSet.fsti(103,14-103,27); use=FStar.GhostSet.fst(53,33-53,35)
              (or
               label_2
               ;; def=FStar.GhostSet.fsti(103,14-103,27); use=FStar.GhostSet.fst(53,33-53,35)
               (Valid
                ;; def=FStar.GhostSet.fsti(103,14-103,27); use=FStar.GhostSet.fst(53,33-53,35)
                (FStar.GhostSet.equal uu___61 @x0 @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(53,33-53,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(53,33-53,35)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(53,33-53,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.GhostSet.fst(53,33-53,35)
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

; QUERY ID: (FStar.GhostSet.lemma_equal_refl, 1)
; STATUS: unsat
