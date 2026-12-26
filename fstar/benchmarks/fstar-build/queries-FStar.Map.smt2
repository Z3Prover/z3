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
; Constructor
(declare-fun FStar.Map.Mkt (Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.Map.Mkt_@0 (Term) Universe)
; Projector
(declare-fun FStar.Map.Mkt_@domain (Term) Term)
; Projector
(declare-fun FStar.Map.Mkt_@key (Term) Term)
; Projector
(declare-fun FStar.Map.Mkt_@mappings (Term) Term)
; Projector
(declare-fun FStar.Map.Mkt_@value (Term) Term)
(declare-fun FStar.Map.__proj__Mkt__item__domain (Universe Term Term Term) Term)
(declare-fun FStar.Map.__proj__Mkt__item__mappings (Universe Term Term Term) Term)
(declare-fun FStar.Map.__proj__Mkt__item__mappings@tok (Universe) Term)
(declare-fun FStar.Map.sel (Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.Map.t (Universe Term Term) Term)
; token
(declare-fun FStar.Map.t@tok (Universe) Term)
(declare-fun FStar.Map.upd (Universe Term Term Term Term Term) Term)
(declare-fun FStar.Set.set (Term) Term)
(declare-fun FStar.Set.singleton (Term Term) Term)
(declare-fun FStar.Set.union (Term Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_c39dcbde8008daf539291457f7b45de7 (Term Term Universe Term Term Term) Term)
(declare-fun Tm_abs_f9175e5047a1c43308228639361027ef (Term Universe Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: key -> Type
(declare-fun Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b (Term Universe) Term)
; x: key -> value
(declare-fun Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 (Term Term Universe) Term)
; projectee: t key value -> F.restricted_t key (fun _ -> value)
(declare-fun Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32 (Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Map.Mkt ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 113)
  (=
   __@x0
   (FStar.Map.Mkt
    (FStar.Map.Mkt_@0 __@x0)
    (FStar.Map.Mkt_@key __@x0)
    (FStar.Map.Mkt_@value __@x0)
    (FStar.Map.Mkt_@mappings __@x0)
    (FStar.Map.Mkt_@domain __@x0)))))
; kick_partial_app
;;; Fact-ids: Name FStar.Map.map_val; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Map.__proj__Mkt__item__mappings@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_23ab4fae25319812063a145599ed8a4f))
  :named @kick_partial_app_23ab4fae25319812063a145599ed8a4f))
; kick_partial_app
;;; Fact-ids: Name FStar.Map.sel; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Map.__proj__Mkt__item__mappings@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_7e5f4b396ddd1722db274e060d4ea5f2))
  :named @kick_partial_app_7e5f4b396ddd1722db274e060d4ea5f2))
; kick_partial_app
;;; Fact-ids: Name FStar.Map.concat; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Map.__proj__Mkt__item__mappings@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_88aa98ceb6ce12c52a916502578a1d8c))
  :named @kick_partial_app_88aa98ceb6ce12c52a916502578a1d8c))
; kick_partial_app
;;; Fact-ids: Name FStar.Map.upd; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Map.__proj__Mkt__item__mappings@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_f9f95675ffe9efda1ca95d3b9e085834))
  :named @kick_partial_app_f9f95675ffe9efda1ca95d3b9e085834))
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
; interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,8-33,11); use=FStar.Map.fst(34,12-34,19)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u2))
     (and
      ;; def=FStar.Map.fst(33,8-33,11); use=FStar.Map.fst(34,12-34,19)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) (Tm_type @u2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Map_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u2)))
    :qid FStar.Map_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
  :named FStar.Map_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
; interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0
;;; Fact-ids: Name FStar.Map.upd; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(43,9-43,19); use=FStar.Map.fst(43,14-44,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u3))
     (and
      ;; def=FStar.Map.fst(43,9-43,19); use=FStar.Map.fst(43,14-44,21)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Map_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u3)))
    :qid FStar.Map_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
  :named FStar.Map_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
; interpretation_Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32
;;; Fact-ids: Name FStar.Map.__proj__Mkt__item__mappings; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,31); use=FStar.Map.fst(33,5-34,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32 @u1))
     (and
      ;; def=FStar.Map.fst(33,5-33,31); use=FStar.Map.fst(33,5-34,19)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (FStar.Map.t @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (FStar.FunctionalExtensionality.restricted_t
           U_zero
           @u1
           @x2
           (Tm_abs_f9175e5047a1c43308228639361027ef @x2 @u1 @x3))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Map_interpretation_Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32.1))
      (IsTotFun @x0)
      ;; def=FStar.Map.fst(33,5-33,31); use=FStar.Map.fst(33,5-34,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Map_interpretation_Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32.2))
      ;; def=FStar.Map.fst(33,5-33,31); use=FStar.Map.fst(33,5-34,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 Prims.eqtype) (HasType @x3 (Tm_type @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Map_interpretation_Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32 @u1)))
    :qid FStar.Map_interpretation_Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32))
  :named FStar.Map_interpretation_Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32))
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
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 113 (Term_constr_id (FStar.Map.Mkt @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Map.Mkt @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Map.Mkt))
  :named constructor_distinct_FStar.Map.Mkt))
; Constructor distinct
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 104 (Term_constr_id (FStar.Map.t @u0 @x1 @x2)))
    :pattern ((FStar.Map.t @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Map.t))
  :named constructor_distinct_FStar.Map.t))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Map.Mkt @u1 @x2 @x3 @x4 @x5) (FStar.Map.t @u1 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 Prims.eqtype)
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel
       @u0
       @x4
       (FStar.FunctionalExtensionality.restricted_t
        U_zero
        @u1
        @x6
        (Tm_abs_f9175e5047a1c43308228639361027ef @x6 @u1 @x7)))
      (HasTypeFuel @u0 @x5 (FStar.Set.set @x6))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Map.Mkt @u1 @x2 @x3 @x4 @x5) (FStar.Map.t @u1 @x6 @x7)))
    :qid data_elim_FStar.Map.Mkt))
  :named data_elim_FStar.Map.Mkt))
; data constructor typing intro
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 Prims.eqtype)
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel
       @u0
       @x4
       (FStar.FunctionalExtensionality.restricted_t
        U_zero
        @u1
        @x2
        (Tm_abs_f9175e5047a1c43308228639361027ef @x2 @u1 @x3)))
      (HasTypeFuel @u0 @x5 (FStar.Set.set @x2)))
     (HasTypeFuel @u0 (FStar.Map.Mkt @u1 @x2 @x3 @x4 @x5) (FStar.Map.t @u1 @x2 @x3)))
    :pattern ((HasTypeFuel @u0 (FStar.Map.Mkt @u1 @x2 @x3 @x4 @x5) (FStar.Map.t @u1 @x2 @x3)))
    :qid data_typing_intro_FStar.Map.Mkt@tok))
  :named data_typing_intro_FStar.Map.Mkt@tok))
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
; Equation for FStar.Map.sel
;;; Fact-ids: Name FStar.Map.sel; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(38,4-38,7); use=FStar.Map.fst(38,4-38,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Map.sel @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.Map.__proj__Mkt__item__mappings@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.Map.sel @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Map.sel))
  :named equation_FStar.Map.sel))
; Equation for FStar.Map.upd
;;; Fact-ids: Name FStar.Map.upd; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(43,4-43,7); use=FStar.Map.fst(43,4-43,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.Map.Mkt
      @u0
      @x1
      @x2
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u0
       @x1
       (Tm_abs_f9175e5047a1c43308228639361027ef @x1 @u0 @x2)
       (Tm_abs_c39dcbde8008daf539291457f7b45de7 @x1 @x2 @u0 @x5 @x3 @x4))
      (FStar.Set.union
       @x1
       (FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x3)
       (FStar.Set.singleton @x1 @x4))))
    :pattern ((FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Map.upd))
  :named equation_FStar.Map.upd))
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
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe))
   (! (= 105 (Term_constr_id (FStar.Map.t@tok @u0)))
    :pattern ((FStar.Map.t@tok @u0))
    :qid fresh_token_FStar.Map.t@tok))
  :named fresh_token_FStar.Map.t@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Map.t @u2 @x3 @x4))
     (and
      (is-FStar.Map.Mkt @x1)
      (= @u2 (FStar.Map.Mkt_@0 @x1))
      (= @x3 (FStar.Map.Mkt_@key @x1))
      (= @x4 (FStar.Map.Mkt_@value @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Map.t @u2 @x3 @x4)))
    :qid fuel_guarded_inversion_FStar.Map.t))
  :named fuel_guarded_inversion_FStar.Map.t))
; function token typing
;;; Fact-ids: Name FStar.Map.__proj__Mkt__item__mappings; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(34,2-34,10); use=FStar.Map.fst(34,2-34,10)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Map.__proj__Mkt__item__mappings@tok @u0)
     (Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32 @u0))
    :pattern ((FStar.Map.__proj__Mkt__item__mappings@tok @u0))
    :qid function_token_typing_FStar.Map.__proj__Mkt__item__mappings))
  :named function_token_typing_FStar.Map.__proj__Mkt__item__mappings))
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
; interpretation_Tm_abs_c39dcbde8008daf539291457f7b45de7
;;; Fact-ids: Name FStar.Map.upd; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(44,32-44,65); use=FStar.Map.fst(44,32-44,65)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_c39dcbde8008daf539291457f7b45de7 @x1 @x2 @u3 @x4 @x5 @x6) @x0)
     (let ((@lb7 (Prims.op_Equality @x1 @x0 @x6)))
      (ite
       (= @lb7 (BoxBool true))
       @x4
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.Map.__proj__Mkt__item__mappings@tok @u3) @x1) @x2) @x5)
        @x0))))
    :pattern ((ApplyTT (Tm_abs_c39dcbde8008daf539291457f7b45de7 @x1 @x2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_c39dcbde8008daf539291457f7b45de7))
  :named interpretation_Tm_abs_c39dcbde8008daf539291457f7b45de7))
; interpretation_Tm_abs_f9175e5047a1c43308228639361027ef
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=FStar.Map.fst(34,16-34,19)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_f9175e5047a1c43308228639361027ef @x1 @u2 @x3) @x0) @x3)
    :pattern ((ApplyTT (Tm_abs_f9175e5047a1c43308228639361027ef @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_f9175e5047a1c43308228639361027ef))
  :named interpretation_Tm_abs_f9175e5047a1c43308228639361027ef))
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! (and
   ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Map.t@tok @u0))
     :pattern ((FStar.Map.t@tok @u0))
     :qid kinding_FStar.Map.t@tok))
   ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.Map.t@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.Map.t@tok @u0) @x1))
     :qid kinding_FStar.Map.t@tok.1))
   ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x1 Prims.eqtype) (HasType @x2 (Tm_type @u0)))
      (HasType (FStar.Map.t @u0 @x1 @x2) (Tm_type @u0)))
     :pattern ((FStar.Map.t @u0 @x1 @x2))
     :qid kinding_FStar.Map.t@tok.2)))
  :named kinding_FStar.Map.t@tok))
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
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,8-33,11); use=FStar.Map.fst(34,12-34,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1) (Tm_type (U_succ @u1)))
    :pattern ((HasType (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1) (Tm_type (U_succ @u1))))
    :qid kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
  :named kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
; kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0
;;; Fact-ids: Name FStar.Map.upd; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(43,9-43,19); use=FStar.Map.fst(43,14-44,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
  :named kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
; kinding_Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32
;;; Fact-ids: Name FStar.Map.__proj__Mkt__item__mappings; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,31); use=FStar.Map.fst(33,5-34,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32))
  :named kinding_Tm_arrow_c9f786ce572297e1dbd6b5c06ba4cf32))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
; Projector equation
;;; Fact-ids: Name FStar.Map.__proj__Mkt__item__domain; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(35,2-35,8); use=FStar.Map.fst(35,2-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x3) (FStar.Map.Mkt_@domain @x3))
    :pattern ((FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x3))
    :qid proj_equation_FStar.Map.Mkt_@domain))
  :named proj_equation_FStar.Map.Mkt_@domain))
; Projector equation
;;; Fact-ids: Name FStar.Map.__proj__Mkt__item__mappings; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(34,2-34,10); use=FStar.Map.fst(34,2-34,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3) (FStar.Map.Mkt_@mappings @x3))
    :pattern ((FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
    :qid proj_equation_FStar.Map.Mkt_@mappings))
  :named proj_equation_FStar.Map.Mkt_@mappings))
; Projection inverse
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Map.Mkt_@0 (FStar.Map.Mkt @u0 @x1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Map.Mkt @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Map.Mkt_@0))
  :named projection_inverse_FStar.Map.Mkt_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Map.Mkt_@domain (FStar.Map.Mkt @u0 @x1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Map.Mkt @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Map.Mkt_@domain))
  :named projection_inverse_FStar.Map.Mkt_@domain))
; Projection inverse
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Map.Mkt_@key (FStar.Map.Mkt @u0 @x1 @x2 @x3 @x4)) @x1)
    :pattern ((FStar.Map.Mkt @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Map.Mkt_@key))
  :named projection_inverse_FStar.Map.Mkt_@key))
; Projection inverse
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Map.Mkt_@mappings (FStar.Map.Mkt @u0 @x1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Map.Mkt @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Map.Mkt_@mappings))
  :named projection_inverse_FStar.Map.Mkt_@mappings))
; Projection inverse
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Map.Mkt_@value (FStar.Map.Mkt @u0 @x1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Map.Mkt @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Map.Mkt_@value))
  :named projection_inverse_FStar.Map.Mkt_@value))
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
; subterm ordering
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Map.Mkt @u1 @x2 @x3 @x4 @x5) (FStar.Map.t @u1 @x6 @x7))
     (and
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x4 (FStar.Map.Mkt @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x5 (FStar.Map.Mkt @u1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Map.Mkt @u1 @x2 @x3 @x4 @x5) (FStar.Map.t @u1 @x6 @x7)))
    :qid subterm_ordering_FStar.Map.Mkt))
  :named subterm_ordering_FStar.Map.Mkt))
; Name-token correspondence
;;; Fact-ids: Name FStar.Map.__proj__Mkt__item__mappings; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(34,2-34,10); use=FStar.Map.fst(34,2-34,10)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Map.fst(34,2-34,10); use=FStar.Map.fst(34,2-34,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Map.__proj__Mkt__item__mappings@tok @u0) @x1) @x2) @x3)
       (FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (FStar.Map.__proj__Mkt__item__mappings@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Map.__proj__Mkt__item__mappings.1))
    :pattern ((FStar.Map.__proj__Mkt__item__mappings@tok @u0))
    :qid token_correspondence_FStar.Map.__proj__Mkt__item__mappings))
  :named token_correspondence_FStar.Map.__proj__Mkt__item__mappings))
; name-token correspondence
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(33,5-33,6); use=FStar.Map.fst(33,5-33,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (ApplyTT (ApplyTT (FStar.Map.t@tok @u0) @x1) @x2) (FStar.Map.t @u0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (FStar.Map.t@tok @u0) @x1) @x2))
    :pattern ((FStar.Map.t @u0 @x1 @x2))
    :qid token_correspondence_FStar.Map.t@tok))
  :named token_correspondence_FStar.Map.t@tok))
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
;;; Fact-ids: Name FStar.Map.__proj__Mkt__item__domain; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(35,2-35,8); use=FStar.Map.fst(35,2-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2)))
     (HasType (FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x3) (FStar.Set.set @x1)))
    :pattern ((FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x3))
    :qid typing_FStar.Map.__proj__Mkt__item__domain))
  :named typing_FStar.Map.__proj__Mkt__item__domain))
; free var typing
;;; Fact-ids: Name FStar.Map.__proj__Mkt__item__mappings; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(34,2-34,10); use=FStar.Map.fst(34,2-34,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2)))
     (HasType
      (FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
      (FStar.FunctionalExtensionality.restricted_t
       U_zero
       @u0
       @x1
       (Tm_abs_f9175e5047a1c43308228639361027ef @x1 @u0 @x2))))
    :pattern ((FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3))
    :qid typing_FStar.Map.__proj__Mkt__item__mappings))
  :named typing_FStar.Map.__proj__Mkt__item__mappings))
; free var typing
;;; Fact-ids: Name FStar.Map.sel; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(38,4-38,7); use=FStar.Map.fst(38,4-38,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Map.sel @u0 @x1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Map.sel @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Map.sel))
  :named typing_FStar.Map.sel))
; free var typing
;;; Fact-ids: Name FStar.Map.upd; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(43,4-43,7); use=FStar.Map.fst(43,4-43,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 @x2))
     (HasType (FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x5) (FStar.Map.t @u0 @x1 @x2)))
    :pattern ((FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Map.upd))
  :named typing_FStar.Map.upd))
; free var typing
;;; Fact-ids: Name FStar.Set.set; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(21,4-21,7); use=FStar.Set.fsti(21,4-21,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.Set.set @x0) (Tm_type U_zero)))
    :pattern ((FStar.Set.set @x0))
    :qid typing_FStar.Set.set))
  :named typing_FStar.Set.set))
; free var typing
;;; Fact-ids: Name FStar.Set.singleton; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(36,4-36,13); use=FStar.Set.fsti(36,4-36,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
     (HasType (FStar.Set.singleton @x0 @x1) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.singleton @x0 @x1))
    :qid typing_FStar.Set.singleton))
  :named typing_FStar.Set.singleton))
; free var typing
;;; Fact-ids: Name FStar.Set.union; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(39,4-39,9); use=FStar.Set.fsti(39,4-39,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.union @x0 @x1 @x2) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.union @x0 @x1 @x2))
    :qid typing_FStar.Set.union))
  :named typing_FStar.Set.union))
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
; typing_Tm_abs_c39dcbde8008daf539291457f7b45de7
;;; Fact-ids: Name FStar.Map.upd; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(44,32-44,65); use=FStar.Map.fst(44,32-44,65)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_c39dcbde8008daf539291457f7b45de7 @x0 @x1 @u2 @x3 @x4 @x5)
     (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2))
    :pattern ((Tm_abs_c39dcbde8008daf539291457f7b45de7 @x0 @x1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_c39dcbde8008daf539291457f7b45de7))
  :named typing_Tm_abs_c39dcbde8008daf539291457f7b45de7))
; typing_Tm_abs_f9175e5047a1c43308228639361027ef
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map; Name FStar.Map.Mkt; Namespace FStar.Map
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=FStar.Map.fst(34,16-34,19)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_f9175e5047a1c43308228639361027ef @x0 @u1 @x2)
     (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1))
    :pattern ((Tm_abs_f9175e5047a1c43308228639361027ef @x0 @u1 @x2))
    :qid typing_Tm_abs_f9175e5047a1c43308228639361027ef))
  :named typing_Tm_abs_f9175e5047a1c43308228639361027ef))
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
(declare-fun uu___92 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype) (value: Type) (m: FStar.Map.t key value) (k: key) (v: value).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.Map.sel (FStar.Map.upd m k v) k == v ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_SelUpd1’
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
       (HasType @x1 (Tm_type uu___92))
       (HasType @x2 (FStar.Map.t uu___92 @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x1))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(79,45-79,47)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Map.fsti(96,50-96,74); use=FStar.Map.fst(79,45-79,47)
              (or
               label_2
               ;; def=FStar.Map.fsti(96,50-96,74); use=FStar.Map.fst(79,45-79,47)
               (=
                (FStar.Map.sel uu___92 @x0 @x1 (FStar.Map.upd uu___92 @x0 @x1 @x2 @x3 @x4) @x3)
                @x4)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(79,45-79,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(79,45-79,47)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(79,45-79,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(79,45-79,47)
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

; QUERY ID: (FStar.Map.lemma_SelUpd1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Map.lemma_SelUpd1
;;; Fact-ids: Name FStar.Map.lemma_SelUpd1; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 @x2))
     ;; def=FStar.Map.fsti(96,50-96,74); use=FStar.Map.fst(79,4-79,17)
     (= (FStar.Map.sel @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x5) @x4) @x5))
    :pattern ((FStar.Map.sel @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x5) @x4))
    :qid lemma_FStar.Map.lemma_SelUpd1))
  :named lemma_FStar.Map.lemma_SelUpd1))
(push) ;; push{1
; universe local constant
(declare-fun uu___119 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype) (value: Type) (m: FStar.Map.t key value) (k1: key) (k2: key) (v: value).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (~(k2 == k1) ==> FStar.Map.sel (FStar.Map.upd m k2 v) k1 == FStar.Map.sel m k1) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_SelUpd2’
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
       (HasType @x1 (Tm_type uu___119))
       (HasType @x2 (FStar.Map.t uu___119 @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 @x1))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(80,45-80,47)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              (implies
               ;; def=FStar.Map.fsti(100,51-100,58); use=FStar.Map.fst(80,45-80,47)
               (not
                ;; def=FStar.Map.fsti(100,51-100,58); use=FStar.Map.fst(80,45-80,47)
                (= @x4 @x3))
               ;; def=FStar.Map.fsti(100,63-100,94); use=FStar.Map.fst(80,45-80,47)
               (or
                label_2
                ;; def=FStar.Map.fsti(100,63-100,94); use=FStar.Map.fst(80,45-80,47)
                (=
                 (FStar.Map.sel uu___119 @x0 @x1 (FStar.Map.upd uu___119 @x0 @x1 @x2 @x4 @x5) @x3)
                 (FStar.Map.sel uu___119 @x0 @x1 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(80,45-80,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(80,45-80,47)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(80,45-80,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(80,45-80,47)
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

; QUERY ID: (FStar.Map.lemma_SelUpd2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Map.const (Universe Term Term Term) Term)
(declare-fun FStar.Set.complement (Term Term) Term)
(declare-fun FStar.Set.empty (Term) Term)
(declare-fun Tm_abs_21518ee4b99157e11d21cc94616f075a (Term Term Universe Term) Term)
; Equation for FStar.Map.const
;;; Fact-ids: Name FStar.Map.const; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(49,4-49,9); use=FStar.Map.fst(49,4-49,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Map.const @u0 @x1 @x2 @x3)
     (FStar.Map.Mkt
      @u0
      @x1
      @x2
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u0
       @x1
       (Tm_abs_f9175e5047a1c43308228639361027ef @x1 @u0 @x2)
       (Tm_abs_21518ee4b99157e11d21cc94616f075a @x1 @x2 @u0 @x3))
      (FStar.Set.complement @x1 (FStar.Set.empty @x1))))
    :pattern ((FStar.Map.const @u0 @x1 @x2 @x3))
    :qid equation_FStar.Map.const))
  :named equation_FStar.Map.const))
; interpretation_Tm_abs_21518ee4b99157e11d21cc94616f075a
;;; Fact-ids: Name FStar.Map.const; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(49,22-49,23); use=FStar.Map.fst(50,32-50,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (= (ApplyTT (Tm_abs_21518ee4b99157e11d21cc94616f075a @x1 @x2 @u3 @x4) @x0) @x4)
    :pattern ((ApplyTT (Tm_abs_21518ee4b99157e11d21cc94616f075a @x1 @x2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_21518ee4b99157e11d21cc94616f075a))
  :named interpretation_Tm_abs_21518ee4b99157e11d21cc94616f075a))
; free var typing
;;; Fact-ids: Name FStar.Map.const; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(49,4-49,9); use=FStar.Map.fst(49,4-49,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Tm_type @u0)) (HasType @x3 @x2))
     (HasType (FStar.Map.const @u0 @x1 @x2 @x3) (FStar.Map.t @u0 @x1 @x2)))
    :pattern ((FStar.Map.const @u0 @x1 @x2 @x3))
    :qid typing_FStar.Map.const))
  :named typing_FStar.Map.const))
; free var typing
;;; Fact-ids: Name FStar.Set.complement; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(41,4-41,14); use=FStar.Set.fsti(41,4-41,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.Set.set @x0)))
     (HasType (FStar.Set.complement @x0 @x1) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.complement @x0 @x1))
    :qid typing_FStar.Set.complement))
  :named typing_FStar.Set.complement))
; free var typing
;;; Fact-ids: Name FStar.Set.empty; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(33,4-33,9); use=FStar.Set.fsti(33,4-33,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.Set.empty @x0) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.empty @x0))
    :qid typing_FStar.Set.empty))
  :named typing_FStar.Set.empty))
; typing_Tm_abs_21518ee4b99157e11d21cc94616f075a
;;; Fact-ids: Name FStar.Map.const; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(49,22-49,23); use=FStar.Map.fst(50,32-50,33)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_21518ee4b99157e11d21cc94616f075a @x0 @x1 @u2 @x3)
     (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2))
    :pattern ((Tm_abs_21518ee4b99157e11d21cc94616f075a @x0 @x1 @u2 @x3))
    :qid typing_Tm_abs_21518ee4b99157e11d21cc94616f075a))
  :named typing_Tm_abs_21518ee4b99157e11d21cc94616f075a))
(push) ;; push{1
; universe local constant
(declare-fun uu___81 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype) (value: Type) (v: value) (k: key).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.Map.sel (FStar.Map.const v) k == v ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_SelConst’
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
       (HasType @x1 (Tm_type uu___81))
       (HasType @x2 @x1)
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(81,45-81,47)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Map.fsti(104,51-104,73); use=FStar.Map.fst(81,45-81,47)
              (or
               label_2
               ;; def=FStar.Map.fsti(104,51-104,73); use=FStar.Map.fst(81,45-81,47)
               (= (FStar.Map.sel uu___81 @x0 @x1 (FStar.Map.const uu___81 @x0 @x1 @x2) @x3) @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(81,45-81,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(81,45-81,47)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(81,45-81,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(81,45-81,47)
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

; QUERY ID: (FStar.Map.lemma_SelConst, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Map.restrict (Universe Term Term Term Term) Term)
(declare-fun FStar.Set.intersect (Term Term Term) Term)
; Equation for FStar.Map.restrict
;;; Fact-ids: Name FStar.Map.restrict; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(69,4-69,12); use=FStar.Map.fst(69,4-69,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Map.restrict @u0 @x1 @x2 @x3 @x4)
     (FStar.Map.Mkt
      @u0
      @x1
      @x2
      (FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x4)
      (FStar.Set.intersect @x1 @x3 (FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x4))))
    :pattern ((FStar.Map.restrict @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Map.restrict))
  :named equation_FStar.Map.restrict))
; free var typing
;;; Fact-ids: Name FStar.Map.restrict; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(69,4-69,12); use=FStar.Map.fst(69,4-69,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Set.set @x1))
      (HasType @x4 (FStar.Map.t @u0 @x1 @x2)))
     (HasType (FStar.Map.restrict @u0 @x1 @x2 @x3 @x4) (FStar.Map.t @u0 @x1 @x2)))
    :pattern ((FStar.Map.restrict @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Map.restrict))
  :named typing_FStar.Map.restrict))
; free var typing
;;; Fact-ids: Name FStar.Set.intersect; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(40,4-40,13); use=FStar.Set.fsti(40,4-40,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.intersect @x0 @x1 @x2) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.intersect @x0 @x1 @x2))
    :qid typing_FStar.Set.intersect))
  :named typing_FStar.Set.intersect))
(push) ;; push{1
; universe local constant
(declare-fun uu___98 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype)
;   (value: Type)
;   (m: FStar.Map.t key value)
;   (ks: FStar.Set.set key)
;   (k: key).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Map.sel (FStar.Map.restrict ks m) k == FStar.Map.sel m k ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_SelRestrict’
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
       (HasType @x1 (Tm_type uu___98))
       (HasType @x2 (FStar.Map.t uu___98 @x0 @x1))
       (HasType @x3 (FStar.Set.set @x0))
       (HasType @x4 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(82,45-82,47)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Map.fsti(108,54-108,88); use=FStar.Map.fst(82,45-82,47)
              (or
               label_2
               ;; def=FStar.Map.fsti(108,54-108,88); use=FStar.Map.fst(82,45-82,47)
               (=
                (FStar.Map.sel uu___98 @x0 @x1 (FStar.Map.restrict uu___98 @x0 @x1 @x3 @x2) @x4)
                (FStar.Map.sel uu___98 @x0 @x1 @x2 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(82,45-82,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(82,45-82,47)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(82,45-82,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(82,45-82,47)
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

; QUERY ID: (FStar.Map.lemma_SelRestrict, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Map.concat (Universe Term Term Term Term) Term)
(declare-fun FStar.Map.contains (Universe Term Term Term Term) Term)
(declare-fun FStar.Set.mem (Term Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Tm_abs_d5c081c20f14bca8339084199dbc4e00 (Term Term Universe Term Term) Term)
; Equation for FStar.Map.concat
;;; Fact-ids: Name FStar.Map.concat; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(59,4-59,10); use=FStar.Map.fst(59,4-59,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Map.concat @u0 @x1 @x2 @x3 @x4)
     (FStar.Map.Mkt
      @u0
      @x1
      @x2
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u0
       @x1
       (Tm_abs_f9175e5047a1c43308228639361027ef @x1 @u0 @x2)
       (Tm_abs_d5c081c20f14bca8339084199dbc4e00 @x1 @x2 @u0 @x4 @x3))
      (FStar.Set.union
       @x1
       (FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x3)
       (FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x4))))
    :pattern ((FStar.Map.concat @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Map.concat))
  :named equation_FStar.Map.concat))
; Equation for FStar.Map.contains
;;; Fact-ids: Name FStar.Map.contains; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(56,4-56,12); use=FStar.Map.fst(56,4-56,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Map.contains @u0 @x1 @x2 @x3 @x4)
     (FStar.Set.mem @x1 @x4 (FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Map.contains @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Map.contains))
  :named equation_FStar.Map.contains))
; interpretation_Tm_abs_d5c081c20f14bca8339084199dbc4e00
;;; Fact-ids: Name FStar.Map.concat; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(60,32-60,88); use=FStar.Map.fst(60,32-60,88)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_d5c081c20f14bca8339084199dbc4e00 @x1 @x2 @u3 @x4 @x5) @x0)
     (let ((@lb6 (FStar.Set.mem @x1 @x0 (FStar.Map.__proj__Mkt__item__domain @u3 @x1 @x2 @x4))))
      (ite
       (= @lb6 (BoxBool true))
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.Map.__proj__Mkt__item__mappings@tok @u3) @x1) @x2) @x4)
        @x0)
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.Map.__proj__Mkt__item__mappings@tok @u3) @x1) @x2) @x5)
        @x0))))
    :pattern ((ApplyTT (Tm_abs_d5c081c20f14bca8339084199dbc4e00 @x1 @x2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_d5c081c20f14bca8339084199dbc4e00))
  :named interpretation_Tm_abs_d5c081c20f14bca8339084199dbc4e00))
; Lemma: FStar.Set.mem_union
;;; Fact-ids: Name FStar.Set.mem_union; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (FStar.Set.set @x0))
      (HasType @x3 (FStar.Set.set @x0)))
     ;; def=FStar.Set.fsti(71,12-71,58); use=FStar.Set.fsti(71,12-71,58)
     (=
      (FStar.Set.mem @x0 @x1 (FStar.Set.union @x0 @x2 @x3))
      (Prims.op_BarBar (FStar.Set.mem @x0 @x1 @x2) (FStar.Set.mem @x0 @x1 @x3))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.union @x0 @x2 @x3)))
    :qid lemma_FStar.Set.mem_union))
  :named lemma_FStar.Set.mem_union))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
; free var typing
;;; Fact-ids: Name FStar.Map.concat; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(59,4-59,10); use=FStar.Map.fst(59,4-59,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 (FStar.Map.t @u0 @x1 @x2)))
     (HasType (FStar.Map.concat @u0 @x1 @x2 @x3 @x4) (FStar.Map.t @u0 @x1 @x2)))
    :pattern ((FStar.Map.concat @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Map.concat))
  :named typing_FStar.Map.concat))
; free var typing
;;; Fact-ids: Name FStar.Map.contains; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(56,4-56,12); use=FStar.Map.fst(56,4-56,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Map.contains @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Map.contains @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Map.contains))
  :named typing_FStar.Map.contains))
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
; typing_Tm_abs_d5c081c20f14bca8339084199dbc4e00
;;; Fact-ids: Name FStar.Map.concat; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(60,32-60,88); use=FStar.Map.fst(60,32-60,88)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_d5c081c20f14bca8339084199dbc4e00 @x0 @x1 @u2 @x3 @x4)
     (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2))
    :pattern ((Tm_abs_d5c081c20f14bca8339084199dbc4e00 @x0 @x1 @u2 @x3 @x4))
    :qid typing_Tm_abs_d5c081c20f14bca8339084199dbc4e00))
  :named typing_Tm_abs_d5c081c20f14bca8339084199dbc4e00))
(push) ;; push{1
; universe local constant
(declare-fun uu___112 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype)
;   (value: Type)
;   (m1: FStar.Map.t key value)
;   (m2: FStar.Map.t key value)
;   (k: key).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (FStar.Map.contains m2 k ==> FStar.Map.sel (FStar.Map.concat m1 m2) k == FStar.Map.sel m2 k) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_SelConcat1’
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
       (HasType @x1 (Tm_type uu___112))
       (HasType @x2 (FStar.Map.t uu___112 @x0 @x1))
       (HasType @x3 (FStar.Map.t uu___112 @x0 @x1))
       (HasType @x4 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(83,45-83,47)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              (implies
               ;; def=FStar.Map.fsti(112,54-112,67); use=FStar.Map.fst(83,45-83,47)
               (BoxBool_proj_0 (FStar.Map.contains uu___112 @x0 @x1 @x3 @x4))
               ;; def=FStar.Map.fsti(112,72-112,102); use=FStar.Map.fst(83,45-83,47)
               (or
                label_2
                ;; def=FStar.Map.fsti(112,72-112,102); use=FStar.Map.fst(83,45-83,47)
                (=
                 (FStar.Map.sel uu___112 @x0 @x1 (FStar.Map.concat uu___112 @x0 @x1 @x2 @x3) @x4)
                 (FStar.Map.sel uu___112 @x0 @x1 @x3 @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(83,45-83,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(83,45-83,47)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(83,45-83,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(83,45-83,47)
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

; QUERY ID: (FStar.Map.lemma_SelConcat1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Map.lemma_SelConcat1
;;; Fact-ids: Name FStar.Map.lemma_SelConcat1; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x5 @x1)
      ;; def=FStar.Map.fsti(112,54-112,67); use=FStar.Map.fst(83,4-83,20)
      (BoxBool_proj_0 (FStar.Map.contains @u0 @x1 @x2 @x4 @x5)))
     ;; def=FStar.Map.fsti(112,72-112,102); use=FStar.Map.fst(83,4-83,20)
     (=
      (FStar.Map.sel @u0 @x1 @x2 (FStar.Map.concat @u0 @x1 @x2 @x3 @x4) @x5)
      (FStar.Map.sel @u0 @x1 @x2 @x4 @x5)))
    :pattern ((FStar.Map.sel @u0 @x1 @x2 (FStar.Map.concat @u0 @x1 @x2 @x3 @x4) @x5))
    :qid lemma_FStar.Map.lemma_SelConcat1))
  :named lemma_FStar.Map.lemma_SelConcat1))
(push) ;; push{1
; universe local constant
(declare-fun uu___114 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype)
;   (value: Type)
;   (m1: FStar.Map.t key value)
;   (m2: FStar.Map.t key value)
;   (k: key).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (Prims.op_Negation (FStar.Map.contains m2 k) ==>
;           FStar.Map.sel (FStar.Map.concat m1 m2) k == FStar.Map.sel m1 k) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_SelConcat2’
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
       (HasType @x1 (Tm_type uu___114))
       (HasType @x2 (FStar.Map.t uu___114 @x0 @x1))
       (HasType @x3 (FStar.Map.t uu___114 @x0 @x1))
       (HasType @x4 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(84,45-84,47)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              (implies
               (not (BoxBool_proj_0 (FStar.Map.contains uu___114 @x0 @x1 @x3 @x4)))
               ;; def=FStar.Map.fsti(116,77-116,107); use=FStar.Map.fst(84,45-84,47)
               (or
                label_2
                ;; def=FStar.Map.fsti(116,77-116,107); use=FStar.Map.fst(84,45-84,47)
                (=
                 (FStar.Map.sel uu___114 @x0 @x1 (FStar.Map.concat uu___114 @x0 @x1 @x2 @x3) @x4)
                 (FStar.Map.sel uu___114 @x0 @x1 @x2 @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(84,45-84,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(84,45-84,47)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(84,45-84,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(84,45-84,47)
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

; QUERY ID: (FStar.Map.lemma_SelConcat2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Map.map_val (Universe Universe Term Term Term Term Term) Term)
(declare-fun
 Tm_abs_3c361e14024e90ee4b1f2e478eea2011
 (Term Term Universe Term Universe Term Term)
 Term)
; _: a -> b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.FunctionalExtensionality.on; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(123,8-123,12); use=FStar.FunctionalExtensionality.fsti(123,25-123,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.FunctionalExtensionality.fsti(123,8-123,12); use=FStar.FunctionalExtensionality.fsti(123,25-123,35)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.FunctionalExtensionality_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.FunctionalExtensionality_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.FunctionalExtensionality_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; Equation for FStar.Map.map_val
;;; Fact-ids: Name FStar.Map.map_val; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(64,4-64,11); use=FStar.Map.fst(64,4-64,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Map.map_val @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (FStar.Map.Mkt
      @u1
      @x5
      @x3
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u1
       @x5
       (Tm_abs_f9175e5047a1c43308228639361027ef @x5 @u1 @x3)
       (Tm_abs_3c361e14024e90ee4b1f2e478eea2011 @x5 @x3 @u1 @x4 @u0 @x2 @x6))
      (FStar.Map.__proj__Mkt__item__domain @u0 @x5 @x2 @x6)))
    :pattern ((FStar.Map.map_val @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_FStar.Map.map_val))
  :named equation_FStar.Map.map_val))
; interpretation_Tm_abs_3c361e14024e90ee4b1f2e478eea2011
;;; Fact-ids: Name FStar.Map.map_val; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(65,32-65,48); use=FStar.Map.fst(65,32-65,48)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@u5 Universe) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_3c361e14024e90ee4b1f2e478eea2011 @x1 @x2 @u3 @x4 @u5 @x6 @x7) @x0)
     (ApplyTT
      @x4
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.Map.__proj__Mkt__item__mappings@tok @u5) @x1) @x6) @x7)
       @x0)))
    :pattern ((ApplyTT (Tm_abs_3c361e14024e90ee4b1f2e478eea2011 @x1 @x2 @u3 @x4 @u5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_3c361e14024e90ee4b1f2e478eea2011))
  :named interpretation_Tm_abs_3c361e14024e90ee4b1f2e478eea2011))
; kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.FunctionalExtensionality.on; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(123,8-123,12); use=FStar.FunctionalExtensionality.fsti(123,25-123,35)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; free var typing
;;; Fact-ids: Name FStar.Map.map_val; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(64,4-64,11); use=FStar.Map.fst(64,4-64,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))
      (HasType @x5 Prims.eqtype)
      (HasType @x6 (FStar.Map.t @u0 @x5 @x2)))
     (HasType (FStar.Map.map_val @u0 @u1 @x2 @x3 @x4 @x5 @x6) (FStar.Map.t @u1 @x5 @x3)))
    :pattern ((FStar.Map.map_val @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Map.map_val))
  :named typing_FStar.Map.map_val))
; typing_Tm_abs_3c361e14024e90ee4b1f2e478eea2011
;;; Fact-ids: Name FStar.Map.map_val; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(65,32-65,48); use=FStar.Map.fst(65,32-65,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_3c361e14024e90ee4b1f2e478eea2011 @x0 @x1 @u2 @x3 @u4 @x5 @x6)
     (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2))
    :pattern ((Tm_abs_3c361e14024e90ee4b1f2e478eea2011 @x0 @x1 @u2 @x3 @u4 @x5 @x6))
    :qid typing_Tm_abs_3c361e14024e90ee4b1f2e478eea2011))
  :named typing_Tm_abs_3c361e14024e90ee4b1f2e478eea2011))
(push) ;; push{1
; universe local constant
(declare-fun uu___119 () Universe)
; universe local constant
(declare-fun uu___120 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (val1: Type)
;   (val2: Type)
;   (f: (_: val1 -> val2))
;   (key: Prims.eqtype)
;   (m: FStar.Map.t key val1)
;   (k: key).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Map.sel (FStar.Map.map_val f m) k == f (FStar.Map.sel m k) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_SelMapVal’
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
       (HasType @x0 (Tm_type uu___119))
       (HasType @x1 (Tm_type uu___120))
       (HasType @x2 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 uu___119 uu___120))
       (HasType @x3 Prims.eqtype)
       (HasType @x4 (FStar.Map.t uu___119 @x3 @x0))
       (HasType @x5 @x3))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(85,45-85,47)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.Map.fsti(120,52-120,88); use=FStar.Map.fst(85,45-85,47)
              (or
               label_2
               ;; def=FStar.Map.fsti(120,52-120,88); use=FStar.Map.fst(85,45-85,47)
               (=
                (FStar.Map.sel
                 uu___120
                 @x3
                 @x1
                 (FStar.Map.map_val uu___119 uu___120 @x0 @x1 @x2 @x3 @x4)
                 @x5)
                (ApplyTT @x2 (FStar.Map.sel uu___119 @x3 @x0 @x4 @x5)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(85,45-85,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(85,45-85,47)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(85,45-85,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(85,45-85,47)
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

; QUERY ID: (FStar.Map.lemma_SelMapVal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Set.mem_singleton
;;; Fact-ids: Name FStar.Set.mem_singleton; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     ;; def=FStar.Set.fsti(66,12-66,41); use=FStar.Set.fsti(66,12-66,41)
     (= (FStar.Set.mem @x0 @x2 (FStar.Set.singleton @x0 @x1)) (Prims.op_Equality @x0 @x1 @x2)))
    :pattern ((FStar.Set.mem @x0 @x2 (FStar.Set.singleton @x0 @x1)))
    :qid lemma_FStar.Set.mem_singleton))
  :named lemma_FStar.Set.mem_singleton))
(push) ;; push{1
; universe local constant
(declare-fun uu___117 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype) (value: Type) (m: FStar.Map.t key value) (k1: key) (k2: key) (v: value).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Map.contains (FStar.Map.upd m k1 v) k2 == (k1 = k2 || FStar.Map.contains m k2) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_InDomUpd1’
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
       (HasType @x1 (Tm_type uu___117))
       (HasType @x2 (FStar.Map.t uu___117 @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 @x1))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(86,45-86,47)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.Map.fsti(124,52-124,106); use=FStar.Map.fst(86,45-86,47)
              (or
               label_2
               ;; def=FStar.Map.fsti(124,52-124,106); use=FStar.Map.fst(86,45-86,47)
               (=
                (FStar.Map.contains
                 uu___117
                 @x0
                 @x1
                 (FStar.Map.upd uu___117 @x0 @x1 @x2 @x3 @x5)
                 @x4)
                (Prims.op_BarBar
                 (Prims.op_Equality @x0 @x3 @x4)
                 (FStar.Map.contains uu___117 @x0 @x1 @x2 @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(86,45-86,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(86,45-86,47)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(86,45-86,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(86,45-86,47)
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

; QUERY ID: (FStar.Map.lemma_InDomUpd1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Map.lemma_InDomUpd1
;;; Fact-ids: Name FStar.Map.lemma_InDomUpd1; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 @x1)
      (HasType @x6 @x2))
     ;; def=FStar.Map.fsti(124,52-124,106); use=FStar.Map.fst(86,4-86,19)
     (=
      (FStar.Map.contains @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x6) @x5)
      (Prims.op_BarBar (Prims.op_Equality @x1 @x4 @x5) (FStar.Map.contains @u0 @x1 @x2 @x3 @x5))))
    :pattern ((FStar.Map.contains @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x6) @x5))
    :qid lemma_FStar.Map.lemma_InDomUpd1))
  :named lemma_FStar.Map.lemma_InDomUpd1))
(push) ;; push{1
; universe local constant
(declare-fun uu___123 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype) (value: Type) (m: FStar.Map.t key value) (k1: key) (k2: key) (v: value).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (~(k2 == k1) ==> FStar.Map.contains (FStar.Map.upd m k2 v) k1 == FStar.Map.contains m k1) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_InDomUpd2’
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
       (HasType @x1 (Tm_type uu___123))
       (HasType @x2 (FStar.Map.t uu___123 @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 @x1))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(87,45-87,47)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              (implies
               ;; def=FStar.Map.fsti(128,53-128,60); use=FStar.Map.fst(87,45-87,47)
               (not
                ;; def=FStar.Map.fsti(128,53-128,60); use=FStar.Map.fst(87,45-87,47)
                (= @x4 @x3))
               ;; def=FStar.Map.fsti(128,65-128,106); use=FStar.Map.fst(87,45-87,47)
               (or
                label_2
                ;; def=FStar.Map.fsti(128,65-128,106); use=FStar.Map.fst(87,45-87,47)
                (=
                 (FStar.Map.contains
                  uu___123
                  @x0
                  @x1
                  (FStar.Map.upd uu___123 @x0 @x1 @x2 @x4 @x5)
                  @x3)
                 (FStar.Map.contains uu___123 @x0 @x1 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(87,45-87,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(87,45-87,47)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(87,45-87,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(87,45-87,47)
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

; QUERY ID: (FStar.Map.lemma_InDomUpd2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Negation (Term) Term)
; Lemma: FStar.Set.mem_complement
;;; Fact-ids: Name FStar.Set.mem_complement; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.Set.set @x0)))
     ;; def=FStar.Set.fsti(81,12-81,50); use=FStar.Set.fsti(81,12-81,50)
     (=
      (FStar.Set.mem @x0 @x1 (FStar.Set.complement @x0 @x2))
      (Prims.op_Negation (FStar.Set.mem @x0 @x1 @x2))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.complement @x0 @x2)))
    :qid lemma_FStar.Set.mem_complement))
  :named lemma_FStar.Set.mem_complement))
; Lemma: FStar.Set.mem_empty
;;; Fact-ids: Name FStar.Set.mem_empty; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
     (not (BoxBool_proj_0 (FStar.Set.mem @x0 @x1 (FStar.Set.empty @x0)))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.empty @x0)))
    :qid lemma_FStar.Set.mem_empty))
  :named lemma_FStar.Set.mem_empty))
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
; universe local constant
(declare-fun uu___77 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype) (value: Type) (v: value) (k: key).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.Map.contains (FStar.Map.const v) k ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_InDomConstMap’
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
       (HasType @x1 (Tm_type uu___77))
       (HasType @x2 @x1)
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(88,45-88,47)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Map.fsti(132,56-132,78); use=FStar.Map.fst(88,45-88,47)
              (or
               label_2
               ;; def=FStar.Map.fsti(132,56-132,78); use=FStar.Map.fst(88,45-88,47)
               (BoxBool_proj_0
                (FStar.Map.contains uu___77 @x0 @x1 (FStar.Map.const uu___77 @x0 @x1 @x2) @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(88,45-88,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(88,45-88,47)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(88,45-88,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(88,45-88,47)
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

; QUERY ID: (FStar.Map.lemma_InDomConstMap, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___114 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype)
;   (value: Type)
;   (m1: FStar.Map.t key value)
;   (m2: FStar.Map.t key value)
;   (k: key).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Map.contains (FStar.Map.concat m1 m2) k ==
;         (FStar.Map.contains m1 k || FStar.Map.contains m2 k) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_InDomConcat’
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
       (HasType @x1 (Tm_type uu___114))
       (HasType @x2 (FStar.Map.t uu___114 @x0 @x1))
       (HasType @x3 (FStar.Map.t uu___114 @x0 @x1))
       (HasType @x4 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(89,45-89,47)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Map.fsti(136,48-136,109); use=FStar.Map.fst(89,45-89,47)
              (or
               label_2
               ;; def=FStar.Map.fsti(136,48-136,109); use=FStar.Map.fst(89,45-89,47)
               (=
                (FStar.Map.contains uu___114 @x0 @x1 (FStar.Map.concat uu___114 @x0 @x1 @x2 @x3) @x4)
                (Prims.op_BarBar
                 (FStar.Map.contains uu___114 @x0 @x1 @x2 @x4)
                 (FStar.Map.contains uu___114 @x0 @x1 @x3 @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(89,45-89,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(89,45-89,47)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(89,45-89,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(89,45-89,47)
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

; QUERY ID: (FStar.Map.lemma_InDomConcat, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___121 () Universe)
; universe local constant
(declare-fun uu___122 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (val1: Type)
;   (val2: Type)
;   (f: (_: val1 -> val2))
;   (key: Prims.eqtype)
;   (m: FStar.Map.t key val1)
;   (k: key).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Map.contains (FStar.Map.map_val f m) k == FStar.Map.contains m k ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_InMapVal’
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
       (HasType @x0 (Tm_type uu___121))
       (HasType @x1 (Tm_type uu___122))
       (HasType @x2 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 uu___121 uu___122))
       (HasType @x3 Prims.eqtype)
       (HasType @x4 (FStar.Map.t uu___121 @x3 @x0))
       (HasType @x5 @x3))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(90,45-90,47)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.Map.fsti(140,51-140,93); use=FStar.Map.fst(90,45-90,47)
              (or
               label_2
               ;; def=FStar.Map.fsti(140,51-140,93); use=FStar.Map.fst(90,45-90,47)
               (=
                (FStar.Map.contains
                 uu___122
                 @x3
                 @x1
                 (FStar.Map.map_val uu___121 uu___122 @x0 @x1 @x2 @x3 @x4)
                 @x5)
                (FStar.Map.contains uu___121 @x3 @x0 @x4 @x5))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(90,45-90,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(90,45-90,47)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(90,45-90,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(90,45-90,47)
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

; QUERY ID: (FStar.Map.lemma_InMapVal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_AmpAmp (Term Term) Term)
; Lemma: FStar.Set.mem_intersect
;;; Fact-ids: Name FStar.Set.mem_intersect; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (FStar.Set.set @x0))
      (HasType @x3 (FStar.Set.set @x0)))
     ;; def=FStar.Set.fsti(76,12-76,62); use=FStar.Set.fsti(76,12-76,62)
     (=
      (FStar.Set.mem @x0 @x1 (FStar.Set.intersect @x0 @x2 @x3))
      (Prims.op_AmpAmp (FStar.Set.mem @x0 @x1 @x2) (FStar.Set.mem @x0 @x1 @x3))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.intersect @x0 @x2 @x3)))
    :qid lemma_FStar.Set.mem_intersect))
  :named lemma_FStar.Set.mem_intersect))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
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
; universe local constant
(declare-fun uu___110 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype)
;   (value: Type)
;   (m: FStar.Map.t key value)
;   (ks: FStar.Set.set key)
;   (k: key).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Map.contains (FStar.Map.restrict ks m) k ==
;         (FStar.Set.mem k ks && FStar.Map.contains m k) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_InDomRestrict’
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
       (HasType @x1 (Tm_type uu___110))
       (HasType @x2 (FStar.Map.t uu___110 @x0 @x1))
       (HasType @x3 (FStar.Set.set @x0))
       (HasType @x4 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(91,45-91,47)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Map.fsti(144,56-144,116); use=FStar.Map.fst(91,45-91,47)
              (or
               label_2
               ;; def=FStar.Map.fsti(144,56-144,116); use=FStar.Map.fst(91,45-91,47)
               (=
                (FStar.Map.contains
                 uu___110
                 @x0
                 @x1
                 (FStar.Map.restrict uu___110 @x0 @x1 @x3 @x2)
                 @x4)
                (Prims.op_AmpAmp
                 (FStar.Set.mem @x0 @x4 @x3)
                 (FStar.Map.contains uu___110 @x0 @x1 @x2 @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(91,45-91,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(91,45-91,47)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(91,45-91,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(91,45-91,47)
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

; QUERY ID: (FStar.Map.lemma_InDomRestrict, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Map.domain (Universe Term Term Term) Term)
; Equation for FStar.Map.domain
;;; Fact-ids: Name FStar.Map.domain; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(54,4-54,10); use=FStar.Map.fst(54,4-54,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Map.domain @u0 @x1 @x2 @x3) (FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x3))
    :pattern ((FStar.Map.domain @u0 @x1 @x2 @x3))
    :qid equation_FStar.Map.domain))
  :named equation_FStar.Map.domain))
; free var typing
;;; Fact-ids: Name FStar.Map.domain; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(54,4-54,10); use=FStar.Map.fst(54,4-54,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2)))
     (HasType (FStar.Map.domain @u0 @x1 @x2 @x3) (FStar.Set.set @x1)))
    :pattern ((FStar.Map.domain @u0 @x1 @x2 @x3))
    :qid typing_FStar.Map.domain))
  :named typing_FStar.Map.domain))
(push) ;; push{1
; universe local constant
(declare-fun uu___145 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype) (value: Type) (m: FStar.Map.t key value) (k: key).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Map.contains m k = FStar.Set.mem k (FStar.Map.domain m) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_ContainsDom’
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
       (HasType @x1 (Tm_type uu___145))
       (HasType @x2 (FStar.Map.t uu___145 @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(92,45-92,47)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Map.fsti(148,33-148,68); use=FStar.Map.fst(92,45-92,47)
              (or
               label_2
               ;; def=FStar.Map.fsti(148,33-148,68); use=FStar.Map.fst(92,45-92,47)
               (=
                (FStar.Map.contains uu___145 @x0 @x1 @x2 @x3)
                (FStar.Set.mem @x0 @x3 (FStar.Map.domain uu___145 @x0 @x1 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(92,45-92,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(92,45-92,47)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(92,45-92,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(92,45-92,47)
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

; QUERY ID: (FStar.Map.lemma_ContainsDom, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Set.equal (Term Term Term) Term)
; Lemma: FStar.Map.lemma_ContainsDom
;;; Fact-ids: Name FStar.Map.lemma_ContainsDom; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1))
     ;; def=FStar.Map.fsti(148,33-148,68); use=FStar.Map.fst(92,4-92,21)
     (=
      (FStar.Map.contains @u0 @x1 @x2 @x3 @x4)
      (FStar.Set.mem @x1 @x4 (FStar.Map.domain @u0 @x1 @x2 @x3))))
    :pattern ((FStar.Map.contains @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.Set.mem @x1 @x4 (FStar.Map.domain @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Map.lemma_ContainsDom))
  :named lemma_FStar.Map.lemma_ContainsDom))
; Lemma: FStar.Map.lemma_InDomUpd2
;;; Fact-ids: Name FStar.Map.lemma_InDomUpd2; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 @x1)
      (HasType @x6 @x2)
      ;; def=FStar.Map.fsti(128,53-128,60); use=FStar.Map.fst(87,4-87,19)
      (not
       ;; def=FStar.Map.fsti(128,53-128,60); use=FStar.Map.fst(87,4-87,19)
       (= @x5 @x4)))
     ;; def=FStar.Map.fsti(128,65-128,106); use=FStar.Map.fst(87,4-87,19)
     (=
      (FStar.Map.contains @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x5 @x6) @x4)
      (FStar.Map.contains @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Map.contains @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x5 @x6) @x4))
    :qid lemma_FStar.Map.lemma_InDomUpd2))
  :named lemma_FStar.Map.lemma_InDomUpd2))
; Lemma: FStar.Set.lemma_equal_elim
;;; Fact-ids: Name FStar.Set.lemma_equal_elim; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(105,14-105,27); use=FStar.Set.fsti(105,14-105,27)
      (Valid
       ;; def=FStar.Set.fsti(105,14-105,27); use=FStar.Set.fsti(105,14-105,27)
       (FStar.Set.equal @x0 @x1 @x2)))
     ;; def=FStar.Set.fsti(106,14-106,24); use=FStar.Set.fsti(106,14-106,24)
     (= @x1 @x2))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_elim))
  :named lemma_FStar.Set.lemma_equal_elim))
; Lemma: FStar.Set.lemma_equal_intro
;;; Fact-ids: Name FStar.Set.lemma_equal_intro; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(100,15-100,46); use=FStar.Set.fsti(100,15-100,46)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x0)
         ;; def=FStar.Set.fsti(100,26-100,45); use=FStar.Set.fsti(100,26-100,45)
         (= (FStar.Set.mem @x0 @x3 @x1) (FStar.Set.mem @x0 @x3 @x2)))
        :qid lemma_FStar.Set.lemma_equal_intro.1)))
     ;; def=FStar.Set.fsti(101,13-101,26); use=FStar.Set.fsti(101,13-101,26)
     (Valid
      ;; def=FStar.Set.fsti(101,13-101,26); use=FStar.Set.fsti(101,13-101,26)
      (FStar.Set.equal @x0 @x1 @x2)))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_intro))
  :named lemma_FStar.Set.lemma_equal_intro))
; Lemma: FStar.Set.lemma_equal_refl
;;; Fact-ids: Name FStar.Set.lemma_equal_refl; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(110,14-110,24); use=FStar.Set.fsti(110,14-110,24)
      (= @x1 @x2))
     ;; def=FStar.Set.fsti(111,14-111,27); use=FStar.Set.fsti(111,14-111,27)
     (Valid
      ;; def=FStar.Set.fsti(111,14-111,27); use=FStar.Set.fsti(111,14-111,27)
      (FStar.Set.equal @x0 @x1 @x2)))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_refl))
  :named lemma_FStar.Set.lemma_equal_refl))
; free var typing
;;; Fact-ids: Name FStar.Set.equal; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(24,4-24,9); use=FStar.Set.fsti(24,4-24,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.equal @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid typing_FStar.Set.equal))
  :named typing_FStar.Set.equal))
(push) ;; push{1
; universe local constant
(declare-fun uu___105 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype) (value: Type) (m: FStar.Map.t key value) (k: key) (v: value).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Set.equal (FStar.Map.domain (FStar.Map.upd m k v))
;           (FStar.Set.union (FStar.Map.domain m) (FStar.Set.singleton k)) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_UpdDomain’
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
       (HasType @x1 (Tm_type uu___105))
       (HasType @x2 (FStar.Map.t uu___105 @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x1))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(93,45-93,47)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Map.fsti(153,17-153,84); use=FStar.Map.fst(93,45-93,47)
              (or
               label_2
               ;; def=FStar.Map.fsti(153,17-153,84); use=FStar.Map.fst(93,45-93,47)
               (Valid
                ;; def=FStar.Map.fsti(153,17-153,84); use=FStar.Map.fst(93,45-93,47)
                (FStar.Set.equal
                 @x0
                 (FStar.Map.domain uu___105 @x0 @x1 (FStar.Map.upd uu___105 @x0 @x1 @x2 @x3 @x4))
                 (FStar.Set.union
                  @x0
                  (FStar.Map.domain uu___105 @x0 @x1 @x2)
                  (FStar.Set.singleton @x0 @x3))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(93,45-93,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(93,45-93,47)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(93,45-93,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(93,45-93,47)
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

; QUERY ID: (FStar.Map.lemma_UpdDomain, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Map.map_literal (Universe Term Term Term) Term)
; Equation for FStar.Map.map_literal
;;; Fact-ids: Name FStar.Map.map_literal; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(74,4-74,15); use=FStar.Map.fst(74,4-74,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Map.map_literal @u0 @x1 @x2 @x3)
     (FStar.Map.Mkt
      @u0
      @x1
      @x2
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u0
       @x1
       (Tm_abs_f9175e5047a1c43308228639361027ef @x1 @u0 @x2)
       @x3)
      (FStar.Set.complement @x1 (FStar.Set.empty @x1))))
    :pattern ((FStar.Map.map_literal @u0 @x1 @x2 @x3))
    :qid equation_FStar.Map.map_literal))
  :named equation_FStar.Map.map_literal))
; free var typing
;;; Fact-ids: Name FStar.Map.map_literal; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(74,4-74,15); use=FStar.Map.fst(74,4-74,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u0)))
     (HasType (FStar.Map.map_literal @u0 @x1 @x2 @x3) (FStar.Map.t @u0 @x1 @x2)))
    :pattern ((FStar.Map.map_literal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Map.map_literal))
  :named typing_FStar.Map.map_literal))
(push) ;; push{1
; universe local constant
(declare-fun uu___154 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (key: Prims.eqtype) (value: Type) (f: (_: key -> value)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (k: key). {:pattern FStar.Map.sel (FStar.Map.map_literal f) k}
;             FStar.Map.sel (FStar.Map.map_literal f) k == f k) /\
;         FStar.Map.domain (FStar.Map.map_literal f) == FStar.Set.complement FStar.Set.empty ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_map_literal’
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
       (HasType @x1 (Tm_type uu___154))
       (HasType @x2 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 uu___154)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(94,45-94,47)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Map.fsti(157,11-157,85); use=FStar.Map.fst(94,45-94,47)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 @x0)
                 ;; def=FStar.Map.fsti(157,56-157,84); use=FStar.Map.fst(94,45-94,47)
                 (or
                  label_2
                  ;; def=FStar.Map.fsti(157,56-157,84); use=FStar.Map.fst(94,45-94,47)
                  (=
                   (FStar.Map.sel uu___154 @x0 @x1 (FStar.Map.map_literal uu___154 @x0 @x1 @x2) @x5)
                   (ApplyTT @x2 @x5))))
                :pattern
                 ((FStar.Map.sel uu___154 @x0 @x1 (FStar.Map.map_literal uu___154 @x0 @x1 @x2) @x5))
                :qid @query.3))
              ;; def=FStar.Map.fsti(158,11-158,61); use=FStar.Map.fst(94,45-94,47)
              (or
               label_3
               ;; def=FStar.Map.fsti(158,11-158,61); use=FStar.Map.fst(94,45-94,47)
               (=
                (FStar.Map.domain uu___154 @x0 @x1 (FStar.Map.map_literal uu___154 @x0 @x1 @x2))
                (FStar.Set.complement @x0 (FStar.Set.empty @x0)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(94,45-94,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(94,45-94,47)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(94,45-94,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(94,45-94,47)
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Map.lemma_map_literal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Map.equal (Universe Term Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
; Equation for FStar.Map.equal
;;; Fact-ids: Name FStar.Map.equal; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(96,4-96,9); use=FStar.Map.fst(96,4-96,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Map.equal @u0 @x1 @x2 @x3 @x4)
     (Prims.l_and
      (FStar.FunctionalExtensionality.feq
       U_zero
       @u0
       @x1
       (Tm_abs_f9175e5047a1c43308228639361027ef @x1 @u0 @x2)
       (FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
       (FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x4))
      (FStar.Set.equal
       @x1
       (FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x3)
       (FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x4))))
    :pattern ((FStar.Map.equal @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_FStar.Map.equal))
  :named defn_equation_FStar.Map.equal))
; Equation for FStar.Map.equal
;;; Fact-ids: Name FStar.Map.equal; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(96,4-96,9); use=FStar.Map.fst(96,4-96,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.Map.equal @u0 @x1 @x2 @x3 @x4))
     ;; def=FStar.Map.fst(97,4-98,31); use=FStar.Map.fst(97,4-98,31)
     (and
      ;; def=FStar.Map.fst(97,4-97,33); use=FStar.Map.fst(97,4-97,33)
      (Valid
       ;; def=FStar.Map.fst(97,4-97,33); use=FStar.Map.fst(97,4-97,33)
       (FStar.FunctionalExtensionality.feq
        U_zero
        @u0
        @x1
        (Tm_abs_f9175e5047a1c43308228639361027ef @x1 @u0 @x2)
        (FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x3)
        (FStar.Map.__proj__Mkt__item__mappings @u0 @x1 @x2 @x4)))
      ;; def=FStar.Map.fst(98,4-98,31); use=FStar.Map.fst(98,4-98,31)
      (Valid
       ;; def=FStar.Map.fst(98,4-98,31); use=FStar.Map.fst(98,4-98,31)
       (FStar.Set.equal
        @x1
        (FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x3)
        (FStar.Map.__proj__Mkt__item__domain @u0 @x1 @x2 @x4)))))
    :pattern ((FStar.Map.equal @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Map.equal))
  :named equation_FStar.Map.equal))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; free var typing
;;; Fact-ids: Name FStar.Map.equal; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fst(96,4-96,9); use=FStar.Map.fst(96,4-96,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 (FStar.Map.t @u0 @x1 @x2)))
     (HasType (FStar.Map.equal @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Map.equal @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Map.equal))
  :named typing_FStar.Map.equal))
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
; universe local constant
(declare-fun uu___123 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype) (value: Type) (m1: FStar.Map.t key value) (m2: FStar.Map.t key value).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (k: key).
;         FStar.Map.sel m1 k == FStar.Map.sel m2 k /\
;         FStar.Map.contains m1 k = FStar.Map.contains m2 k) /\
;     (forall (pure_result: Prims.unit). FStar.Map.equal m1 m2 ==> p pure_result) ==>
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___123))
       (HasType @x2 (FStar.Map.t uu___123 @x0 @x1))
       (HasType @x3 (FStar.Map.t uu___123 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Map.fsti(173,39-174,75); use=FStar.Map.fst(100,42-100,44)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 @x0)
             ;; def=FStar.Map.fsti(173,50-174,74); use=FStar.Map.fst(100,42-100,44)
             (and
              ;; def=FStar.Map.fsti(173,50-173,70); use=FStar.Map.fst(100,42-100,44)
              (= (FStar.Map.sel uu___123 @x0 @x1 @x2 @x5) (FStar.Map.sel uu___123 @x0 @x1 @x3 @x5))
              ;; def=FStar.Map.fsti(174,45-174,74); use=FStar.Map.fst(100,42-100,44)
              (=
               (FStar.Map.contains uu___123 @x0 @x1 @x2 @x5)
               (FStar.Map.contains uu___123 @x0 @x1 @x3 @x5))))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(100,42-100,44)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Map.fsti(175,38-175,51); use=FStar.Map.fst(100,42-100,44)
              (or
               label_2
               ;; def=FStar.Map.fsti(175,38-175,51); use=FStar.Map.fst(100,42-100,44)
               (Valid
                ;; def=FStar.Map.fsti(175,38-175,51); use=FStar.Map.fst(100,42-100,44)
                (FStar.Map.equal uu___123 @x0 @x1 @x2 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(100,42-100,44)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(100,42-100,44)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(100,42-100,44)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(100,42-100,44)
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

; QUERY ID: (FStar.Map.lemma_equal_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Map.lemma_equal_intro
;;; Fact-ids: Name FStar.Map.lemma_equal_intro; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 (FStar.Map.t @u0 @x1 @x2))
      ;; def=FStar.Map.fsti(173,39-174,75); use=FStar.Map.fst(100,4-100,21)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         ;; def=FStar.Map.fsti(173,50-174,74); use=FStar.Map.fst(100,4-100,21)
         (and
          ;; def=FStar.Map.fsti(173,50-173,70); use=FStar.Map.fst(100,4-100,21)
          (= (FStar.Map.sel @u0 @x1 @x2 @x3 @x5) (FStar.Map.sel @u0 @x1 @x2 @x4 @x5))
          ;; def=FStar.Map.fsti(174,45-174,74); use=FStar.Map.fst(100,4-100,21)
          (= (FStar.Map.contains @u0 @x1 @x2 @x3 @x5) (FStar.Map.contains @u0 @x1 @x2 @x4 @x5))))
        :qid lemma_FStar.Map.lemma_equal_intro.1)))
     ;; def=FStar.Map.fsti(175,38-175,51); use=FStar.Map.fst(100,4-100,21)
     (Valid
      ;; def=FStar.Map.fsti(175,38-175,51); use=FStar.Map.fst(100,4-100,21)
      (FStar.Map.equal @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Map.equal @u0 @x1 @x2 @x3 @x4))
    :qid lemma_FStar.Map.lemma_equal_intro))
  :named lemma_FStar.Map.lemma_equal_intro))
(push) ;; push{1
; universe local constant
(declare-fun uu___77 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype) (value: Type) (m1: FStar.Map.t key value) (m2: FStar.Map.t key value).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (FStar.Map.equal m1 m2 <==> m1 == m2) ==> p pure_result) ==>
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___77))
       (HasType @x2 (FStar.Map.t uu___77 @x0 @x1))
       (HasType @x3 (FStar.Map.t uu___77 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(101,42-101,44)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Map.fsti(183,37-183,64); use=FStar.Map.fst(101,42-101,44)
              (or
               label_2
               ;; def=FStar.Map.fsti(183,37-183,64); use=FStar.Map.fst(101,42-101,44)
               (iff
                ;; def=FStar.Map.fsti(183,38-183,49); use=FStar.Map.fst(101,42-101,44)
                (Valid
                 ;; def=FStar.Map.fsti(183,38-183,49); use=FStar.Map.fst(101,42-101,44)
                 (FStar.Map.equal uu___77 @x0 @x1 @x2 @x3))
                ;; def=FStar.Map.fsti(183,55-183,63); use=FStar.Map.fst(101,42-101,44)
                (= @x2 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(101,42-101,44)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(101,42-101,44)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(101,42-101,44)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(101,42-101,44)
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

; QUERY ID: (FStar.Map.lemma_equal_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Map.lemma_equal_elim
;;; Fact-ids: Name FStar.Map.lemma_equal_elim; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 (FStar.Map.t @u0 @x1 @x2)))
     ;; def=FStar.Map.fsti(183,37-183,64); use=FStar.Map.fst(101,4-101,20)
     (iff
      ;; def=FStar.Map.fsti(183,38-183,49); use=FStar.Map.fst(101,4-101,20)
      (Valid
       ;; def=FStar.Map.fsti(183,38-183,49); use=FStar.Map.fst(101,4-101,20)
       (FStar.Map.equal @u0 @x1 @x2 @x3 @x4))
      ;; def=FStar.Map.fsti(183,55-183,63); use=FStar.Map.fst(101,4-101,20)
      (= @x3 @x4)))
    :pattern ((FStar.Map.equal @u0 @x1 @x2 @x3 @x4))
    :qid lemma_FStar.Map.lemma_equal_elim))
  :named lemma_FStar.Map.lemma_equal_elim))
(push) ;; push{1
; universe local constant
(declare-fun uu___55 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (key: Prims.eqtype) (value: Type) (m1: FStar.Map.t key value) (m2: FStar.Map.t key value).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     m1 == m2 /\ (forall (pure_result: Prims.unit). FStar.Map.equal m1 m2 ==> p pure_result) ==>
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___55))
       (HasType @x2 (FStar.Map.t uu___55 @x0 @x1))
       (HasType @x3 (FStar.Map.t uu___55 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Map.fsti(188,39-188,49); use=FStar.Map.fst(102,42-102,44)
          (= @x2 @x3)
          ;; def=Prims.fst(409,36-409,97); use=FStar.Map.fst(102,42-102,44)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Map.fsti(189,39-189,52); use=FStar.Map.fst(102,42-102,44)
              (or
               label_2
               ;; def=FStar.Map.fsti(189,39-189,52); use=FStar.Map.fst(102,42-102,44)
               (Valid
                ;; def=FStar.Map.fsti(189,39-189,52); use=FStar.Map.fst(102,42-102,44)
                (FStar.Map.equal uu___55 @x0 @x1 @x2 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(102,42-102,44)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(102,42-102,44)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(102,42-102,44)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Map.fst(102,42-102,44)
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

; QUERY ID: (FStar.Map.lemma_equal_refl, 1)
; STATUS: unsat
