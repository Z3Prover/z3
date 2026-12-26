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
(declare-fun FStar.Cardinality.Universes.Mk (Universe Universe Term) Term)
; Projector
(declare-fun FStar.Cardinality.Universes.Mk_@0 (Term) Universe)
; Projector
(declare-fun FStar.Cardinality.Universes.Mk_@1 (Term) Universe)
; Projector
(declare-fun FStar.Cardinality.Universes.Mk_@f (Term) Term)
; Constructor
(declare-fun FStar.Cardinality.Universes.type_powerset (Universe Universe Term) Term)
; token
(declare-fun FStar.Cardinality.Universes.type_powerset@tok (Universe Universe) Term)
(declare-fun FStar.Functions.is_inj (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.powerset (Universe Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_595f139d091b49f00427621a6c2c3958 (Term Universe Universe Term Term) Term)
(declare-fun Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a (Term Universe Universe Term Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; _: a -> Prims.GTot b
(declare-fun Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd (Term Term Universe Universe) Term)
; _: Type -> Prims.GTot bool
(declare-fun Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c (Universe) Term)
; _: a -> Prims.GTot Prims.bool
(declare-fun Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 (Term Universe) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Cardinality.Universes.Mk ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 115)
  (=
   __@x0
   (FStar.Cardinality.Universes.Mk
    (FStar.Cardinality.Universes.Mk_@0 __@x0)
    (FStar.Cardinality.Universes.Mk_@1 __@x0)
    (FStar.Cardinality.Universes.Mk_@f __@x0)))))
; interpretation_Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(9,22-9,43); use=FStar.Cardinality.Universes.fst(9,22-9,43)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c @u1))
     ;; def=FStar.Cardinality.Universes.fst(9,22-9,43); use=FStar.Cardinality.Universes.fst(9,22-9,43)
     (forall ((@x2 Term))
      (! (implies (HasType @x2 (Tm_type @u1)) (HasType (ApplyTT @x0 @x2) Prims.bool))
       :pattern ((ApplyTT @x0 @x2))
       :qid
        FStar.Cardinality.Universes_interpretation_Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c @u1)))
    :qid FStar.Cardinality.Universes_interpretation_Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c))
  :named FStar.Cardinality.Universes_interpretation_Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c))
; interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd
;;; Fact-ids: Name FStar.List.Tot.Base.map_gtot; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(208,14-208,18); use=FStar.List.Tot.Base.fst(208,22-208,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4))
     ;; def=FStar.List.Tot.Base.fst(208,14-208,18); use=FStar.List.Tot.Base.fst(208,22-208,33)
     (forall ((@x5 Term))
      (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
       :pattern ((ApplyTT @x0 @x5))
       :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
; interpretation_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5
;;; Fact-ids: Name FStar.Seq.Properties.ghost_find_l; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(340,23-340,48); use=FStar.Seq.Properties.fsti(340,34-340,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x1 @u2))
     ;; def=FStar.Seq.Properties.fsti(340,23-340,48); use=FStar.Seq.Properties.fsti(340,34-340,48)
     (forall ((@x3 Term))
      (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.bool))
       :pattern ((ApplyTT @x0 @x3))
       :qid FStar.Seq.Properties_interpretation_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x1 @u2)))
    :qid FStar.Seq.Properties_interpretation_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5))
  :named FStar.Seq.Properties_interpretation_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5))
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
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(10,4-10,6); use=FStar.Cardinality.Universes.fst(10,4-10,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= 115 (Term_constr_id (FStar.Cardinality.Universes.Mk @u0 @u1 @x2)))
    :pattern ((FStar.Cardinality.Universes.Mk @u0 @u1 @x2))
    :qid constructor_distinct_FStar.Cardinality.Universes.Mk))
  :named constructor_distinct_FStar.Cardinality.Universes.Mk))
; Constructor distinct
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(9,5-9,18); use=FStar.Cardinality.Universes.fst(9,5-9,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= 106 (Term_constr_id (FStar.Cardinality.Universes.type_powerset @u0 @u1 @x2)))
    :pattern ((FStar.Cardinality.Universes.type_powerset @u0 @u1 @x2))
    :qid constructor_distinct_FStar.Cardinality.Universes.type_powerset))
  :named constructor_distinct_FStar.Cardinality.Universes.type_powerset))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(10,4-10,6); use=FStar.Cardinality.Universes.fst(10,4-10,6)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Cardinality.Universes.Mk @u1 @u2 @x3)
      (FStar.Cardinality.Universes.type_powerset @u1 @u2 @x4))
     (and (= @x3 @x4) (HasTypeFuel @u0 @x3 (Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Cardinality.Universes.Mk @u1 @u2 @x3)
       (FStar.Cardinality.Universes.type_powerset @u1 @u2 @x4)))
    :qid data_elim_FStar.Cardinality.Universes.Mk))
  :named data_elim_FStar.Cardinality.Universes.Mk))
; data constructor typing intro
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(10,4-10,6); use=FStar.Cardinality.Universes.fst(10,4-10,6)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x3 (Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c @u1)) (= @x3 @x4))
     (HasTypeFuel
      @u0
      (FStar.Cardinality.Universes.Mk @u1 @u2 @x3)
      (FStar.Cardinality.Universes.type_powerset @u1 @u2 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Cardinality.Universes.Mk @u1 @u2 @x3)
       (FStar.Cardinality.Universes.type_powerset @u1 @u2 @x4)))
    :qid data_typing_intro_FStar.Cardinality.Universes.Mk@tok))
  :named data_typing_intro_FStar.Cardinality.Universes.Mk@tok))
; Equation for FStar.Functions.is_inj
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(8,4-8,10); use=FStar.Functions.fsti(8,4-8,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4)
     (Prims.l_Forall @u0 @x2 (Tm_abs_595f139d091b49f00427621a6c2c3958 @x2 @u0 @u1 @x3 @x4)))
    :pattern ((FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
    :qid defn_equation_FStar.Functions.is_inj))
  :named defn_equation_FStar.Functions.is_inj))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Functions.is_inj
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(8,4-8,10); use=FStar.Functions.fsti(8,4-8,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
     ;; def=FStar.Functions.fsti(9,2-9,47); use=FStar.Functions.fsti(9,2-9,47)
     (forall ((@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x5 @x2)
         (HasType @x6 @x2)
         ;; def=FStar.Functions.fsti(9,22-9,34); use=FStar.Functions.fsti(9,22-9,34)
         (= (ApplyTT @x4 @x5) (ApplyTT @x4 @x6)))
        ;; def=FStar.Functions.fsti(9,39-9,47); use=FStar.Functions.fsti(9,39-9,47)
        (= @x5 @x6))
       :qid equation_FStar.Functions.is_inj.1)))
    :pattern ((FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Functions.is_inj))
  :named equation_FStar.Functions.is_inj))
; Equation for FStar.Functions.powerset
;;; Fact-ids: Name FStar.Functions.powerset; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(27,4-27,12); use=FStar.Functions.fsti(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Functions.powerset @u0 @x1)
     (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x1 @u0))
    :pattern ((FStar.Functions.powerset @u0 @x1))
    :qid equation_FStar.Functions.powerset))
  :named equation_FStar.Functions.powerset))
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
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 107 (Term_constr_id (FStar.Cardinality.Universes.type_powerset@tok @u0 @u1)))
    :pattern ((FStar.Cardinality.Universes.type_powerset@tok @u0 @u1))
    :qid fresh_token_FStar.Cardinality.Universes.type_powerset@tok))
  :named fresh_token_FStar.Cardinality.Universes.type_powerset@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(9,5-9,18); use=FStar.Cardinality.Universes.fst(9,5-9,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Cardinality.Universes.type_powerset @u2 @u3 @x4))
     (and
      (is-FStar.Cardinality.Universes.Mk @x1)
      (= @u2 (FStar.Cardinality.Universes.Mk_@0 @x1))
      (= @u3 (FStar.Cardinality.Universes.Mk_@1 @x1))
      (= @x4 (FStar.Cardinality.Universes.Mk_@f @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Cardinality.Universes.type_powerset @u2 @u3 @x4)))
    :qid fuel_guarded_inversion_FStar.Cardinality.Universes.type_powerset))
  :named fuel_guarded_inversion_FStar.Cardinality.Universes.type_powerset))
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
; interpretation_Tm_abs_595f139d091b49f00427621a6c2c3958
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,9-9,47); use=FStar.Functions.fsti(9,9-9,47)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_595f139d091b49f00427621a6c2c3958 @x1 @u2 @u3 @x4 @x5) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x1 @u2 @u3 @x4 @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_595f139d091b49f00427621a6c2c3958 @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_595f139d091b49f00427621a6c2c3958))
  :named interpretation_Tm_abs_595f139d091b49f00427621a6c2c3958))
; interpretation_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,9-9,47); use=FStar.Functions.fsti(9,9-9,47)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x1 @u2 @u3 @x4 @x5 @x6) @x0)
     (Prims.l_imp
      (Prims.eq2 @u3 @x4 (ApplyTT @x5 @x6) (ApplyTT @x5 @x0))
      (Prims.eq2 @u2 @x1 @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x1 @u2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a))
  :named interpretation_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a))
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! (and
   ;; def=FStar.Cardinality.Universes.fst(9,5-9,18); use=FStar.Cardinality.Universes.fst(9,5-9,18)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Cardinality.Universes.type_powerset@tok @u0 @u1))
     :pattern ((FStar.Cardinality.Universes.type_powerset@tok @u0 @u1))
     :qid kinding_FStar.Cardinality.Universes.type_powerset@tok))
   ;; def=FStar.Cardinality.Universes.fst(9,5-9,18); use=FStar.Cardinality.Universes.fst(9,5-9,18)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (implies
      (HasType @x2 (Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c @u0))
      (HasType
       (FStar.Cardinality.Universes.type_powerset @u0 @u1 @x2)
       (Tm_type (U_max (U_succ @u0) @u1))))
     :pattern ((FStar.Cardinality.Universes.type_powerset @u0 @u1 @x2))
     :qid kinding_FStar.Cardinality.Universes.type_powerset@tok.1)))
  :named kinding_FStar.Cardinality.Universes.type_powerset@tok))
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
; kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd
;;; Fact-ids: Name FStar.List.Tot.Base.map_gtot; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(208,14-208,18); use=FStar.List.Tot.Base.fst(208,22-208,33)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3)
     (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3)
       (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
; kinding_Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(9,22-9,43); use=FStar.Cardinality.Universes.fst(9,22-9,43)
  (forall ((@u0 Universe))
   (! (HasType (Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c @u0) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c))
  :named kinding_Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c))
; kinding_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5
;;; Fact-ids: Name FStar.Seq.Properties.ghost_find_l; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(340,23-340,48); use=FStar.Seq.Properties.fsti(340,34-340,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5))
  :named kinding_Tm_ghost_arrow_50cc3b6c18cd4de99b71df7a75d775a5))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,2-9,47); use=FStar.Functions.fsti(9,2-9,47)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_595f139d091b49f00427621a6c2c3958 @x1 @u0 @u2 @x3 @x4)))
     ;; def=FStar.Functions.fsti(9,2-9,47); use=FStar.Functions.fsti(9,2-9,47)
     (forall ((@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x5 @x1)
         (HasType @x6 @x1)
         ;; def=FStar.Functions.fsti(9,22-9,34); use=FStar.Functions.fsti(9,22-9,34)
         (= (ApplyTT @x4 @x5) (ApplyTT @x4 @x6)))
        ;; def=FStar.Functions.fsti(9,39-9,47); use=FStar.Functions.fsti(9,39-9,47)
        (= @x5 @x6))
       :qid l_quant_interp_709c0178ac3b2acecffcf26d8844f4f8.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_595f139d091b49f00427621a6c2c3958 @x1 @u0 @u2 @x3 @x4))))
    :qid l_quant_interp_709c0178ac3b2acecffcf26d8844f4f8))
  :named l_quant_interp_709c0178ac3b2acecffcf26d8844f4f8))
; Projection inverse
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(10,4-10,6); use=FStar.Cardinality.Universes.fst(10,4-10,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= (FStar.Cardinality.Universes.Mk_@0 (FStar.Cardinality.Universes.Mk @u0 @u1 @x2)) @u0)
    :pattern ((FStar.Cardinality.Universes.Mk @u0 @u1 @x2))
    :qid projection_inverse_FStar.Cardinality.Universes.Mk_@0))
  :named projection_inverse_FStar.Cardinality.Universes.Mk_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(10,4-10,6); use=FStar.Cardinality.Universes.fst(10,4-10,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= (FStar.Cardinality.Universes.Mk_@1 (FStar.Cardinality.Universes.Mk @u0 @u1 @x2)) @u1)
    :pattern ((FStar.Cardinality.Universes.Mk @u0 @u1 @x2))
    :qid projection_inverse_FStar.Cardinality.Universes.Mk_@1))
  :named projection_inverse_FStar.Cardinality.Universes.Mk_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(10,4-10,6); use=FStar.Cardinality.Universes.fst(10,4-10,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= (FStar.Cardinality.Universes.Mk_@f (FStar.Cardinality.Universes.Mk @u0 @u1 @x2)) @x2)
    :pattern ((FStar.Cardinality.Universes.Mk @u0 @u1 @x2))
    :qid projection_inverse_FStar.Cardinality.Universes.Mk_@f))
  :named projection_inverse_FStar.Cardinality.Universes.Mk_@f))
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
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(10,4-10,6); use=FStar.Cardinality.Universes.fst(10,4-10,6)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Cardinality.Universes.Mk @u1 @u2 @x3)
      (FStar.Cardinality.Universes.type_powerset @u1 @u2 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Cardinality.Universes.Mk @u1 @u2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Cardinality.Universes.Mk @u1 @u2 @x3)
       (FStar.Cardinality.Universes.type_powerset @u1 @u2 @x4)))
    :qid subterm_ordering_FStar.Cardinality.Universes.Mk))
  :named subterm_ordering_FStar.Cardinality.Universes.Mk))
; name-token correspondence
;;; Fact-ids: Name FStar.Cardinality.Universes.type_powerset; Namespace FStar.Cardinality.Universes; Name FStar.Cardinality.Universes.Mk; Namespace FStar.Cardinality.Universes
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(9,5-9,18); use=FStar.Cardinality.Universes.fst(9,5-9,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (FStar.Cardinality.Universes.type_powerset@tok @u0 @u1) @x2)
     (FStar.Cardinality.Universes.type_powerset @u0 @u1 @x2))
    :pattern ((ApplyTT (FStar.Cardinality.Universes.type_powerset@tok @u0 @u1) @x2))
    :pattern ((FStar.Cardinality.Universes.type_powerset @u0 @u1 @x2))
    :qid token_correspondence_FStar.Cardinality.Universes.type_powerset@tok))
  :named token_correspondence_FStar.Cardinality.Universes.type_powerset@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(8,4-8,10); use=FStar.Functions.fsti(8,4-8,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType (FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Functions.is_inj))
  :named typing_FStar.Functions.is_inj))
; free var typing
;;; Fact-ids: Name FStar.Functions.powerset; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(27,4-27,12); use=FStar.Functions.fsti(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Functions.powerset @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Functions.powerset @u0 @x1))
    :qid typing_FStar.Functions.powerset))
  :named typing_FStar.Functions.powerset))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; typing_Tm_abs_595f139d091b49f00427621a6c2c3958
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,9-9,47); use=FStar.Functions.fsti(9,9-9,47)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_595f139d091b49f00427621a6c2c3958 @x0 @u1 @u2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_595f139d091b49f00427621a6c2c3958 @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_595f139d091b49f00427621a6c2c3958))
  :named typing_Tm_abs_595f139d091b49f00427621a6c2c3958))
; typing_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,9-9,47); use=FStar.Functions.fsti(9,9-9,47)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x0 @u1 @u2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x0 @u1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a))
  :named typing_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a))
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
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (=
     (FStar.Cardinality.Universes.type_powerset @u0 @u1 @x2)
     (ApplyTT (FStar.Cardinality.Universes.type_powerset@tok @u0 @u1) @x2))
    :pattern ((FStar.Cardinality.Universes.type_powerset @u0 @u1 @x2))
    :qid @kick_partial_app_a033c8ebbd5f0a0936a7a76797e5098b))
  :named @kick_partial_app_a033c8ebbd5f0a0936a7a76797e5098b))
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Functions.is_inj FStar.Cardinality.Universes.type_powerset ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: FStar.Functions.powerset Type) (y: FStar.Functions.powerset Type).
;             FStar.Cardinality.Universes.type_powerset x ==
;             FStar.Cardinality.Universes.type_powerset y ==>
;             x == y) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inj_type_powerset’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.Cardinality.Universes.fst(23,2-23,97)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Cardinality.Universes.fst(22,33-22,65); use=FStar.Cardinality.Universes.fst(23,2-23,97)
              (or
               label_2
               ;; def=FStar.Cardinality.Universes.fst(22,33-22,65); use=FStar.Cardinality.Universes.fst(23,2-23,97)
               (Valid
                ;; def=FStar.Cardinality.Universes.fst(22,33-22,65); use=FStar.Cardinality.Universes.fst(23,2-23,97)
                (FStar.Functions.is_inj
                 (U_succ a)
                 (U_max (U_succ (U_succ a)) (U_succ b))
                 (Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c a)
                 (Tm_type (U_max (U_succ a) b))
                 (FStar.Cardinality.Universes.type_powerset@tok a b)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(23,2-23,97)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(23,2-23,97)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(23,2-23,97)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(23,2-23,97)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Cardinality.Universes.fst(23,2-23,97)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=FStar.Classical.fsti(233,12-233,43); use=FStar.Cardinality.Universes.fst(23,12-23,26)
             (forall ((@x3 Term) (@x4 Term))
              (! (implies
                (and
                 (HasType @x3 (FStar.Functions.powerset (U_succ a) (Tm_type a)))
                 (HasType @x4 (FStar.Functions.powerset (U_succ a) (Tm_type a)))
                 ;; def=FStar.Cardinality.Universes.fst(13,20-13,72); use=FStar.Cardinality.Universes.fst(23,12-23,26)
                 (=
                  (FStar.Cardinality.Universes.type_powerset a b @x3)
                  (FStar.Cardinality.Universes.type_powerset a b @x4)))
                ;; def=FStar.Classical.fsti(52,21-52,24); use=FStar.Cardinality.Universes.fst(23,12-23,26)
                (= @x3 @x4))
               :qid @query.4)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(23,2-23,97)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(23,2-23,97)
             (ApplyTT @x1 @x2)))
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

; QUERY ID: (FStar.Cardinality.Universes.inj_type_powerset, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: Type -> Type
(declare-fun Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3 (Universe Universe) Term)
; kinding_Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(32,26-32,58); use=FStar.Cardinality.Universes.fst(32,26-32,58)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3 @u0 @u1)
     (Tm_type (U_max (U_succ (U_succ @u0)) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3 @u0 @u1)
       (Tm_type (U_max (U_succ (U_succ @u0)) (U_succ @u1)))))
    :qid kinding_Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3))
  :named kinding_Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(32,26-32,58); use=FStar.Cardinality.Universes.fst(32,26-32,58)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3 @u2 @u3)))
    :qid FStar.Cardinality.Universes_pre_typing_Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3))
  :named FStar.Cardinality.Universes_pre_typing_Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3))
; interpretation_Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(32,26-32,58); use=FStar.Cardinality.Universes.fst(32,26-32,58)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3 @u1 @u2))
     (and
      ;; def=FStar.Cardinality.Universes.fst(32,26-32,58); use=FStar.Cardinality.Universes.fst(32,26-32,58)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_type (U_max (U_succ @u1) @u2)))
         (HasType (ApplyTT @x0 @x3) (Tm_type @u1)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Cardinality.Universes_interpretation_Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3 @u1 @u2)))
    :qid FStar.Cardinality.Universes_interpretation_Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3))
  :named FStar.Cardinality.Universes_interpretation_Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3))
; _: powerset Type -> Type
(declare-fun Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a (Universe) Term)
; kinding_Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(34,15-34,46); use=FStar.Cardinality.Universes.fst(34,15-34,46)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a))
  :named kinding_Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(34,15-34,46); use=FStar.Cardinality.Universes.fst(34,15-34,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a @u2)))
    :qid FStar.Cardinality.Universes_pre_typing_Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a))
  :named FStar.Cardinality.Universes_pre_typing_Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a))
; interpretation_Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(34,15-34,46); use=FStar.Cardinality.Universes.fst(34,15-34,46)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a @u1))
     (and
      ;; def=FStar.Cardinality.Universes.fst(34,15-34,46); use=FStar.Cardinality.Universes.fst(34,15-34,46)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.Functions.powerset (U_succ @u1) (Tm_type @u1)))
         (HasType (ApplyTT @x0 @x2) (Tm_type @u1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Cardinality.Universes_interpretation_Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a @u1)))
    :qid FStar.Cardinality.Universes_interpretation_Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a))
  :named FStar.Cardinality.Universes_interpretation_Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a))

; _: (_: Type -> Prims.GTot bool) -> Type
(declare-fun Tm_arrow_c9f18d2c515d6459f83deda4a45583ca (Universe Universe) Term)
; kinding_Tm_arrow_c9f18d2c515d6459f83deda4a45583ca
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(9,22-9,68); use=FStar.Cardinality.Universes.fst(33,58-37,26)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_c9f18d2c515d6459f83deda4a45583ca @u0 @u1)
     (Tm_type (U_max (U_succ (U_succ @u0)) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_c9f18d2c515d6459f83deda4a45583ca @u0 @u1)
       (Tm_type (U_max (U_succ (U_succ @u0)) (U_succ @u1)))))
    :qid kinding_Tm_arrow_c9f18d2c515d6459f83deda4a45583ca))
  :named kinding_Tm_arrow_c9f18d2c515d6459f83deda4a45583ca))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(9,22-9,68); use=FStar.Cardinality.Universes.fst(33,58-37,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c9f18d2c515d6459f83deda4a45583ca @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c9f18d2c515d6459f83deda4a45583ca @u2 @u3)))
    :qid FStar.Cardinality.Universes_pre_typing_Tm_arrow_c9f18d2c515d6459f83deda4a45583ca))
  :named FStar.Cardinality.Universes_pre_typing_Tm_arrow_c9f18d2c515d6459f83deda4a45583ca))
; interpretation_Tm_arrow_c9f18d2c515d6459f83deda4a45583ca
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(9,22-9,68); use=FStar.Cardinality.Universes.fst(33,58-37,26)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c9f18d2c515d6459f83deda4a45583ca @u1 @u2))
     (and
      ;; def=FStar.Cardinality.Universes.fst(9,22-9,68); use=FStar.Cardinality.Universes.fst(33,58-37,26)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c @u1))
         (HasType (ApplyTT @x0 @x3) (Tm_type (U_max (U_succ @u1) @u2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Cardinality.Universes_interpretation_Tm_arrow_c9f18d2c515d6459f83deda4a45583ca.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c9f18d2c515d6459f83deda4a45583ca @u1 @u2)))
    :qid FStar.Cardinality.Universes_interpretation_Tm_arrow_c9f18d2c515d6459f83deda4a45583ca))
  :named FStar.Cardinality.Universes_interpretation_Tm_arrow_c9f18d2c515d6459f83deda4a45583ca))


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (=
     (FStar.Cardinality.Universes.type_powerset @u0 @u1 @x2)
     (ApplyTT (FStar.Cardinality.Universes.type_powerset@tok @u0 @u1) @x2))
    :pattern ((FStar.Cardinality.Universes.type_powerset @u0 @u1 @x2))
    :qid @kick_partial_app_a033c8ebbd5f0a0936a7a76797e5098b))
  :named @kick_partial_app_a033c8ebbd5f0a0936a7a76797e5098b))



; x: (_: Type -> Prims.GTot bool) -> Prims.GTot Type
(declare-fun Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b (Universe) Term)
; kinding_Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(9,22-32,58); use=FStar.Cardinality.Universes.fst(36,4-36,12)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b))
  :named kinding_Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(9,22-32,58); use=FStar.Cardinality.Universes.fst(36,4-36,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b @u2)))
    :qid FStar.Cardinality.Universes_pre_typing_Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b))
  :named FStar.Cardinality.Universes_pre_typing_Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b))
; interpretation_Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(9,22-32,58); use=FStar.Cardinality.Universes.fst(36,4-36,12)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b @u1))
     (and
      ;; def=FStar.Cardinality.Universes.fst(9,22-32,58); use=FStar.Cardinality.Universes.fst(36,4-36,12)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_type @u1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Cardinality.Universes_interpretation_Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b @u1)))
    :qid FStar.Cardinality.Universes_interpretation_Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b))
  :named FStar.Cardinality.Universes_interpretation_Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b))
(declare-fun Tm_abs_eed894fa226f69d49e2f1bd9e0465523 (Universe Term Universe) Term)
; typing_Tm_abs_eed894fa226f69d49e2f1bd9e0465523
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fsti(31,36-31,43); use=FStar.Cardinality.Universes.fst(36,4-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_abs_eed894fa226f69d49e2f1bd9e0465523 @u0 @x1 @u2)
     (Tm_arrow_f0d7493ccbcf7a227fbc1e90697bad3b @u0))
    :pattern ((Tm_abs_eed894fa226f69d49e2f1bd9e0465523 @u0 @x1 @u2))
    :qid typing_Tm_abs_eed894fa226f69d49e2f1bd9e0465523))
  :named typing_Tm_abs_eed894fa226f69d49e2f1bd9e0465523))
; interpretation_Tm_abs_eed894fa226f69d49e2f1bd9e0465523
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fsti(31,36-31,43); use=FStar.Cardinality.Universes.fst(36,4-36,12)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (=
     (ApplyTT (Tm_abs_eed894fa226f69d49e2f1bd9e0465523 @u1 @x2 @u3) @x0)
     (ApplyTT @x2 (FStar.Cardinality.Universes.type_powerset @u1 @u3 @x0)))
    :pattern ((ApplyTT (Tm_abs_eed894fa226f69d49e2f1bd9e0465523 @u1 @x2 @u3) @x0))
    :qid interpretation_Tm_abs_eed894fa226f69d49e2f1bd9e0465523))
  :named interpretation_Tm_abs_eed894fa226f69d49e2f1bd9e0465523))




(declare-fun Tm_abs_dc3d46e9200998976017326e91aed168 (Universe Term Universe) Term)
; typing_Tm_abs_dc3d46e9200998976017326e91aed168
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(34,58-34,77); use=FStar.Cardinality.Universes.fst(34,58-34,77)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_abs_dc3d46e9200998976017326e91aed168 @u0 @x1 @u2)
     (Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a @u0))
    :pattern ((Tm_abs_dc3d46e9200998976017326e91aed168 @u0 @x1 @u2))
    :qid typing_Tm_abs_dc3d46e9200998976017326e91aed168))
  :named typing_Tm_abs_dc3d46e9200998976017326e91aed168))
; interpretation_Tm_abs_dc3d46e9200998976017326e91aed168
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(34,58-34,77); use=FStar.Cardinality.Universes.fst(34,58-34,77)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (=
     (ApplyTT (Tm_abs_dc3d46e9200998976017326e91aed168 @u1 @x2 @u3) @x0)
     (ApplyTT @x2 (FStar.Cardinality.Universes.type_powerset @u1 @u3 @x0)))
    :pattern ((ApplyTT (Tm_abs_dc3d46e9200998976017326e91aed168 @u1 @x2 @u3) @x0))
    :qid interpretation_Tm_abs_dc3d46e9200998976017326e91aed168))
  :named interpretation_Tm_abs_dc3d46e9200998976017326e91aed168))
(declare-fun Tm_refine_6c075d575e9ec4ea49e97204ea568cb1 (Universe Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(33,15-33,56); use=FStar.Cardinality.Universes.fst(32,83-39,32)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_refine_6c075d575e9ec4ea49e97204ea568cb1 @u0 @u1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6c075d575e9ec4ea49e97204ea568cb1 @u0 @u1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6c075d575e9ec4ea49e97204ea568cb1))
  :named refinement_kinding_Tm_refine_6c075d575e9ec4ea49e97204ea568cb1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(33,15-33,56); use=FStar.Cardinality.Universes.fst(32,83-39,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6c075d575e9ec4ea49e97204ea568cb1 @u2 @u3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Cardinality.Universes.fst(32,83-39,32)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Cardinality.Universes.fst(32,83-39,32)
       (Valid
        ;; def=FStar.Cardinality.Universes.fst(33,31-33,39); use=FStar.Cardinality.Universes.fst(32,83-39,32)
        (FStar.Functions.is_inj
         (U_max (U_succ (U_succ @u2)) (U_succ @u3))
         (U_succ @u2)
         (Tm_type (U_max (U_succ @u2) @u3))
         (Tm_type @u2)
         @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6c075d575e9ec4ea49e97204ea568cb1 @u2 @u3 @x4)))
    :qid refinement_interpretation_Tm_refine_6c075d575e9ec4ea49e97204ea568cb1))
  :named refinement_interpretation_Tm_refine_6c075d575e9ec4ea49e97204ea568cb1))
; haseq for Tm_refine_6c075d575e9ec4ea49e97204ea568cb1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(33,15-33,56); use=FStar.Cardinality.Universes.fst(32,83-39,32)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6c075d575e9ec4ea49e97204ea568cb1 @u0 @u1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6c075d575e9ec4ea49e97204ea568cb1 @u0 @u1 @x2))))
    :qid haseqTm_refine_6c075d575e9ec4ea49e97204ea568cb1))
  :named haseqTm_refine_6c075d575e9ec4ea49e97204ea568cb1))
; _: unit -> Lemma (requires is_inj f) (ensures l_False)
(declare-fun Tm_arrow_41ac48e5a7240da50a82feb83cb538c1 (Universe Universe Term) Term)
; kinding_Tm_arrow_41ac48e5a7240da50a82feb83cb538c1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(33,10-33,56); use=FStar.Cardinality.Universes.fst(32,83-39,32)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_41ac48e5a7240da50a82feb83cb538c1 @u0 @u1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_41ac48e5a7240da50a82feb83cb538c1 @u0 @u1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_41ac48e5a7240da50a82feb83cb538c1))
  :named kinding_Tm_arrow_41ac48e5a7240da50a82feb83cb538c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(33,10-33,56); use=FStar.Cardinality.Universes.fst(32,83-39,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_41ac48e5a7240da50a82feb83cb538c1 @u2 @u3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_41ac48e5a7240da50a82feb83cb538c1 @u2 @u3 @x4)))
    :qid FStar.Cardinality.Universes_pre_typing_Tm_arrow_41ac48e5a7240da50a82feb83cb538c1))
  :named FStar.Cardinality.Universes_pre_typing_Tm_arrow_41ac48e5a7240da50a82feb83cb538c1))
; interpretation_Tm_arrow_41ac48e5a7240da50a82feb83cb538c1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Cardinality.Universes.fst(33,10-33,56); use=FStar.Cardinality.Universes.fst(32,83-39,32)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_41ac48e5a7240da50a82feb83cb538c1 @u1 @u2 @x3))
     (and
      ;; def=FStar.Cardinality.Universes.fst(33,10-33,56); use=FStar.Cardinality.Universes.fst(32,83-39,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Cardinality.Universes.fst(32,83-39,32)
          (Valid
           ;; def=FStar.Cardinality.Universes.fst(33,31-33,39); use=FStar.Cardinality.Universes.fst(32,83-39,32)
           (FStar.Functions.is_inj
            (U_max (U_succ (U_succ @u1)) (U_succ @u2))
            (U_succ @u1)
            (Tm_type (U_max (U_succ @u1) @u2))
            (Tm_type @u1)
            @x3))
          (HasType @x4 Prims.unit))
         (HasType (ApplyTT @x0 @x4) (Tm_refine_6c075d575e9ec4ea49e97204ea568cb1 @u1 @u2 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Cardinality.Universes_interpretation_Tm_arrow_41ac48e5a7240da50a82feb83cb538c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_41ac48e5a7240da50a82feb83cb538c1 @u1 @u2 @x3)))
    :qid FStar.Cardinality.Universes_interpretation_Tm_arrow_41ac48e5a7240da50a82feb83cb538c1))
  :named FStar.Cardinality.Universes_interpretation_Tm_arrow_41ac48e5a7240da50a82feb83cb538c1))


; Encoding query formula : forall (f: (_: Type -> Type)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). ~(FStar.Functions.is_inj f) ==> p pure_result) ==>
;     (forall (_: Prims.unit).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post Prims.unit).
;           FStar.Functions.is_inj f ==>
;           (forall (b: (_: FStar.Functions.powerset Type -> Type)).
;               (fun x -> f (FStar.Cardinality.Universes.type_powerset x)) == b ==>
;               (forall (pure_result: Prims.unit).
;                   FStar.Functions.is_inj FStar.Cardinality.Universes.type_powerset ==>
;                   (forall (any_result: Type).
;                       Type == any_result ==>
;                       (forall (any_result: (_: (_: Type -> Prims.GTot Prims.bool) -> Type)).
;                           FStar.Cardinality.Universes.type_powerset == any_result ==>
;                           (forall (any_result: (_: Type -> Type)).
;                               f == any_result ==>
;                               FStar.Functions.is_inj FStar.Cardinality.Universes.type_powerset /\
;                               FStar.Functions.is_inj f /\
;                               (forall (pure_result: Prims.unit).
;                                   FStar.Functions.is_inj (fun x ->
;                                         f (FStar.Cardinality.Universes.type_powerset x)) ==>
;                                   (forall (pure_result: Prims.unit).
;                                       ~(FStar.Functions.is_inj b) ==> p pure_result)))))))) /\
;     (forall (any_result:
;         (_: Prims.unit
;             -> FStar.Pervasives.Lemma (requires FStar.Functions.is_inj f) (ensures Prims.l_False)))
;         (any_result:
;         (_: Prims.unit
;             -> FStar.Pervasives.Lemma (requires FStar.Functions.is_inj f) (ensures Prims.l_False)))
;         (pure_result: Prims.unit).
;         (FStar.Functions.is_inj f ==> Prims.l_False) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let no_inj_universes’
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
      (HasType @x0 (Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3 a b))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Cardinality.Universes.fst(32,83-39,32)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Cardinality.Universes.fst(32,68-32,81); use=FStar.Cardinality.Universes.fst(32,83-39,32)
              (or
               label_2
               ;; def=FStar.Cardinality.Universes.fst(32,68-32,81); use=FStar.Cardinality.Universes.fst(32,83-39,32)
               (not
                ;; def=FStar.Cardinality.Universes.fst(32,70-32,80); use=FStar.Cardinality.Universes.fst(32,83-39,32)
                (Valid
                 ;; def=FStar.Cardinality.Universes.fst(32,70-32,80); use=FStar.Cardinality.Universes.fst(32,83-39,32)
                 (FStar.Functions.is_inj
                  (U_max (U_succ (U_succ a)) (U_succ b))
                  (U_succ a)
                  (Tm_type (U_max (U_succ a) b))
                  (Tm_type a)
                  @x0)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(32,83-39,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(32,83-39,32)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(32,83-39,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(32,83-39,32)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Cardinality.Universes.fst(32,83-39,32)
         (and
          ;; def=FStar.Cardinality.Universes.fst(32,83-39,32); use=FStar.Cardinality.Universes.fst(32,83-39,32)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.unit)
             ;; def=Prims.fst(373,4-373,44); use=FStar.Cardinality.Universes.fst(32,83-39,32)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                 ;; def=FStar.Cardinality.Universes.fst(33,31-33,39); use=FStar.Cardinality.Universes.fst(33,58-37,26)
                 (Valid
                  ;; def=FStar.Cardinality.Universes.fst(33,31-33,39); use=FStar.Cardinality.Universes.fst(33,58-37,26)
                  (FStar.Functions.is_inj
                   (U_max (U_succ (U_succ a)) (U_succ b))
                   (U_succ a)
                   (Tm_type (U_max (U_succ a) b))
                   (Tm_type a)
                   @x0)))
                ;; def=Prims.fst(381,28-381,49); use=FStar.Cardinality.Universes.fst(33,58-37,26)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 (Tm_arrow_c9037eaca4e1ce4c8f02610e241ad12a a))
                    ;; def=FStar.Cardinality.Universes.fst(34,8-34,77); use=FStar.Cardinality.Universes.fst(34,8-34,77)
                    (= (Tm_abs_dc3d46e9200998976017326e91aed168 a @x0 b) @x4))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.Cardinality.Universes.fst(35,4-35,21)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.unit)
                       ;; def=FStar.Cardinality.Universes.fst(22,33-22,65); use=FStar.Cardinality.Universes.fst(35,4-35,21)
                       (Valid
                        ;; def=FStar.Cardinality.Universes.fst(22,33-22,65); use=FStar.Cardinality.Universes.fst(35,4-35,21)
                        (FStar.Functions.is_inj
                         (U_succ a)
                         (U_max (U_succ (U_succ a)) (U_succ b))
                         (Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c a)
                         (Tm_type (U_max (U_succ a) b))
                         (FStar.Cardinality.Universes.type_powerset@tok a b))))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Cardinality.Universes.fst(33,58-37,26)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 (Tm_type (U_max (U_succ (U_succ a)) (U_succ b))))
                          ;; def=FStar.Functions.fsti(29,18-29,19); use=FStar.Cardinality.Universes.fst(33,58-37,26)
                          (= (Tm_type (U_max (U_succ a) b)) @x6))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Cardinality.Universes.fst(33,58-37,26)
                         (forall ((@x7 Term))
                          (! (implies
                            (and
                             (HasType @x7 (Tm_arrow_c9f18d2c515d6459f83deda4a45583ca a b))
                             ;; def=FStar.Functions.fsti(29,29-29,30); use=FStar.Cardinality.Universes.fst(33,58-37,26)
                             (= (FStar.Cardinality.Universes.type_powerset@tok a b) @x7))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Cardinality.Universes.fst(33,58-37,26)
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType @x8 (Tm_arrow_32972f8aa45871df9544cc8e6ccd28b3 a b))
                                ;; def=FStar.Functions.fsti(29,47-29,48); use=FStar.Cardinality.Universes.fst(33,58-37,26)
                                (= @x0 @x8))
                               ;; def=Prims.fst(409,29-409,97); use=FStar.Cardinality.Universes.fst(36,4-36,12)
                               (and
                                ;; def=FStar.Functions.fsti(30,20-30,28); use=FStar.Cardinality.Universes.fst(36,4-36,12)
                                (or
                                 label_3
                                 ;; def=FStar.Functions.fsti(30,20-30,28); use=FStar.Cardinality.Universes.fst(36,4-36,12)
                                 (Valid
                                  ;; def=FStar.Functions.fsti(30,20-30,28); use=FStar.Cardinality.Universes.fst(36,4-36,12)
                                  (FStar.Functions.is_inj
                                   (U_succ a)
                                   (U_max (U_succ (U_succ a)) (U_succ b))
                                   (Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c a)
                                   (Tm_type (U_max (U_succ a) b))
                                   (FStar.Cardinality.Universes.type_powerset@tok a b))))
                                ;; def=FStar.Functions.fsti(30,32-30,40); use=FStar.Cardinality.Universes.fst(36,4-36,12)
                                (or
                                 label_4
                                 ;; def=FStar.Functions.fsti(30,32-30,40); use=FStar.Cardinality.Universes.fst(36,4-36,12)
                                 (Valid
                                  ;; def=FStar.Functions.fsti(30,32-30,40); use=FStar.Cardinality.Universes.fst(36,4-36,12)
                                  (FStar.Functions.is_inj
                                   (U_max (U_succ (U_succ a)) (U_succ b))
                                   (U_succ a)
                                   (Tm_type (U_max (U_succ a) b))
                                   (Tm_type a)
                                   @x0)))
                                ;; def=Prims.fst(409,36-409,97); use=FStar.Cardinality.Universes.fst(36,4-36,12)
                                (forall ((@x9 Term))
                                 (! (implies
                                   (and
                                    (HasType @x9 Prims.unit)
                                    ;; def=FStar.Functions.fsti(31,19-31,44); use=FStar.Cardinality.Universes.fst(36,4-36,12)
                                    (Valid
                                     ;; def=FStar.Functions.fsti(31,19-31,44); use=FStar.Cardinality.Universes.fst(36,4-36,12)
                                     (FStar.Functions.is_inj
                                      (U_succ a)
                                      (U_succ a)
                                      (Tm_ghost_arrow_3c71c2c02c96bc7996d64a6bb363c45c a)
                                      (Tm_type a)
                                      (Tm_abs_eed894fa226f69d49e2f1bd9e0465523 a @x0 b))))
                                   ;; def=Prims.fst(409,36-409,97); use=FStar.Cardinality.Universes.fst(37,4-37,19)
                                   (forall ((@x10 Term))
                                    (! (implies
                                      (and
                                       (HasType @x10 Prims.unit)
                                       ;; def=FStar.Cardinality.Cantor.fsti(13,10-13,23); use=FStar.Cardinality.Universes.fst(37,4-37,19)
                                       (not
                                        ;; def=FStar.Cardinality.Cantor.fsti(13,12-13,22); use=FStar.Cardinality.Universes.fst(37,4-37,19)
                                        (Valid
                                         ;; def=FStar.Cardinality.Cantor.fsti(13,12-13,22); use=FStar.Cardinality.Universes.fst(37,4-37,19)
                                         (FStar.Functions.is_inj
                                          (U_succ a)
                                          (U_succ a)
                                          (FStar.Functions.powerset (U_succ a) (Tm_type a))
                                          (Tm_type a)
                                          @x4))))
                                      ;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(37,4-37,19)
                                      (or
                                       label_5
                                       ;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(37,4-37,19)
                                       (Valid
                                        ;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(37,4-37,19)
                                        (ApplyTT @x3 @x10))))
                                     :qid @query.11)))
                                  :qid @query.10))))
                              :qid @query.9)))
                           :qid @query.8)))
                        :qid @query.7)))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Cardinality.Universes.fst(32,83-39,32)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Tm_arrow_41ac48e5a7240da50a82feb83cb538c1 a b @x0))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Cardinality.Universes.fst(32,83-39,32)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (Tm_arrow_41ac48e5a7240da50a82feb83cb538c1 a b @x0))
                ;; def=Prims.fst(409,36-409,97); use=FStar.Cardinality.Universes.fst(39,12-39,25)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.unit)
                    ;; def=FStar.Classical.fsti(52,12-52,25); use=FStar.Cardinality.Universes.fst(39,12-39,25)
                    (implies
                     ;; def=FStar.Cardinality.Universes.fst(33,31-33,39); use=FStar.Cardinality.Universes.fst(39,12-39,25)
                     (Valid
                      ;; def=FStar.Cardinality.Universes.fst(33,31-33,39); use=FStar.Cardinality.Universes.fst(39,12-39,25)
                      (FStar.Functions.is_inj
                       (U_max (U_succ (U_succ a)) (U_succ b))
                       (U_succ a)
                       (Tm_type (U_max (U_succ a) b))
                       (Tm_type a)
                       @x0))
                     ;; def=FStar.Cardinality.Universes.fst(33,50-33,55); use=FStar.Cardinality.Universes.fst(39,12-39,25)
                     false))
                   ;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(39,12-39,25)
                   (Valid
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Cardinality.Universes.fst(39,12-39,25)
                    (ApplyTT @x1 @x4)))
                  :qid @query.14)))
               :qid @query.13)))
            :qid @query.12))))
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

; QUERY ID: (FStar.Cardinality.Universes.no_inj_universes, 1)
; STATUS: unsat
