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

(declare-fun FStar.Functions.is_bij (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.is_inj (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.is_inverse_of (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.Functions.is_surj (Universe Universe Term Term Term) Term)
(declare-fun FStar.IndefiniteDescription.indefinite_description_ghost (Universe Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 (Term Universe Universe Term Term) Term)
(declare-fun Tm_abs_595f139d091b49f00427621a6c2c3958 (Term Universe Universe Term Term) Term)
(declare-fun Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_d74eb59ccc664597813572c870b6c41a (Term Universe Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; _: a -> Prims.GTot b
(declare-fun Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd (Term Term Universe Universe) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_6f7ed314c16302398e68803a14017f08 (Universe Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; Equation for FStar.Functions.is_bij
;;; Fact-ids: Name FStar.Functions.is_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(14,4-14,10); use=FStar.Functions.fsti(14,4-14,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4)
     (Prims.l_and
      (FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4)
      (FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4))
    :qid defn_equation_FStar.Functions.is_bij))
  :named defn_equation_FStar.Functions.is_bij))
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
; Equation for FStar.Functions.is_inverse_of
;;; Fact-ids: Name FStar.Functions.is_inverse_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(24,4-24,17); use=FStar.Functions.fsti(24,4-24,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Functions.is_inverse_of @u0 @u1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x2 (Tm_abs_d74eb59ccc664597813572c870b6c41a @x2 @u0 @x4 @x5)))
    :pattern ((FStar.Functions.is_inverse_of @u0 @u1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.Functions.is_inverse_of))
  :named defn_equation_FStar.Functions.is_inverse_of))
; Equation for FStar.Functions.is_surj
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(11,4-11,11); use=FStar.Functions.fsti(11,4-11,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4)
     (Prims.l_Forall @u1 @x3 (Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x3 @u1 @u0 @x2 @x4)))
    :pattern ((FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4))
    :qid defn_equation_FStar.Functions.is_surj))
  :named defn_equation_FStar.Functions.is_surj))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Functions.is_bij
;;; Fact-ids: Name FStar.Functions.is_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(14,4-14,10); use=FStar.Functions.fsti(14,4-14,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4))
     ;; def=FStar.Functions.fsti(15,2-15,23); use=FStar.Functions.fsti(15,2-15,23)
     (and
      ;; def=FStar.Functions.fsti(15,2-15,10); use=FStar.Functions.fsti(15,2-15,10)
      (Valid
       ;; def=FStar.Functions.fsti(15,2-15,10); use=FStar.Functions.fsti(15,2-15,10)
       (FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
      ;; def=FStar.Functions.fsti(15,14-15,23); use=FStar.Functions.fsti(15,14-15,23)
      (Valid
       ;; def=FStar.Functions.fsti(15,14-15,23); use=FStar.Functions.fsti(15,14-15,23)
       (FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4))))
    :pattern ((FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Functions.is_bij))
  :named equation_FStar.Functions.is_bij))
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
; Equation for FStar.Functions.is_inverse_of
;;; Fact-ids: Name FStar.Functions.is_inverse_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(24,4-24,17); use=FStar.Functions.fsti(24,4-24,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.Functions.is_inverse_of @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=FStar.Functions.fsti(25,2-25,28); use=FStar.Functions.fsti(25,2-25,28)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x2)
        ;; def=FStar.Functions.fsti(25,16-25,28); use=FStar.Functions.fsti(25,16-25,28)
        (= (ApplyTT @x4 (ApplyTT @x5 @x6)) @x6))
       :qid equation_FStar.Functions.is_inverse_of.1)))
    :pattern ((FStar.Functions.is_inverse_of @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Functions.is_inverse_of))
  :named equation_FStar.Functions.is_inverse_of))
; Equation for FStar.Functions.is_surj
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(11,4-11,11); use=FStar.Functions.fsti(11,4-11,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4))
     ;; def=FStar.Functions.fsti(12,2-12,38); use=FStar.Functions.fsti(12,2-12,38)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 @x3)
        ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
        (exists ((@x6 Term))
         (! (and
           (HasType @x6 @x2)
           ;; def=FStar.Functions.fsti(12,30-12,38); use=FStar.Functions.fsti(12,30-12,38)
           (= (ApplyTT @x4 @x6) @x5))
          :qid equation_FStar.Functions.is_surj.2)))
       :qid equation_FStar.Functions.is_surj.1)))
    :pattern ((FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Functions.is_surj))
  :named equation_FStar.Functions.is_surj))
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
; haseq for Tm_refine_6f7ed314c16302398e68803a14017f08
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1))))
    :qid haseqTm_refine_6f7ed314c16302398e68803a14017f08))
  :named haseqTm_refine_6f7ed314c16302398e68803a14017f08))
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
; interpretation_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x1 @u2 @u3 @x4 @x5 @x6) @x0)
     (Prims.eq2 @u3 @x4 (ApplyTT @x5 @x0) @x6))
    :pattern ((ApplyTT (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x1 @u2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2))
  :named interpretation_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2))
; interpretation_Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,2-12,38); use=FStar.Functions.fsti(12,2-12,38)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x1 @u2 @u3 @x4 @x5) @x0)
     (Prims.l_Exists @u3 @x4 (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x4 @u3 @u2 @x1 @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591))
  :named interpretation_Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591))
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
; interpretation_Tm_abs_d74eb59ccc664597813572c870b6c41a
;;; Fact-ids: Name FStar.Functions.is_inverse_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(25,2-25,28); use=FStar.Functions.fsti(25,2-25,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d74eb59ccc664597813572c870b6c41a @x1 @u2 @x3 @x4) @x0)
     (Prims.eq2 @u2 @x1 (ApplyTT @x3 (ApplyTT @x4 @x0)) @x0))
    :pattern ((ApplyTT (Tm_abs_d74eb59ccc664597813572c870b6c41a @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d74eb59ccc664597813572c870b6c41a))
  :named interpretation_Tm_abs_d74eb59ccc664597813572c870b6c41a))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Functions.is_inverse_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(25,2-25,28); use=FStar.Functions.fsti(25,2-25,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_d74eb59ccc664597813572c870b6c41a @x1 @u0 @x2 @x3)))
     ;; def=FStar.Functions.fsti(25,2-25,28); use=FStar.Functions.fsti(25,2-25,28)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=FStar.Functions.fsti(25,16-25,28); use=FStar.Functions.fsti(25,16-25,28)
        (= (ApplyTT @x2 (ApplyTT @x3 @x4)) @x4))
       :qid l_quant_interp_1dfaa4b9a1f6a6f04ba2b7fe146a0efe.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_d74eb59ccc664597813572c870b6c41a @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_1dfaa4b9a1f6a6f04ba2b7fe146a0efe))
  :named l_quant_interp_1dfaa4b9a1f6a6f04ba2b7fe146a0efe))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Exists @u0 @x1 (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x1 @u0 @u2 @x3 @x4 @x5)))
     ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
     (exists ((@x6 Term))
      (! (and
        (HasType @x6 @x1)
        ;; def=FStar.Functions.fsti(12,30-12,38); use=FStar.Functions.fsti(12,30-12,38)
        (= (ApplyTT @x4 @x6) @x5))
       :qid l_quant_interp_51057bc8427b60b7b8a0cad60466d275.1)))
    :pattern
     ((Valid
       (Prims.l_Exists @u0 @x1 (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x1 @u0 @u2 @x3 @x4 @x5))))
    :qid l_quant_interp_51057bc8427b60b7b8a0cad60466d275))
  :named l_quant_interp_51057bc8427b60b7b8a0cad60466d275))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,2-12,38); use=FStar.Functions.fsti(12,2-12,38)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x1 @u0 @u2 @x3 @x4)))
     ;; def=FStar.Functions.fsti(12,2-12,38); use=FStar.Functions.fsti(12,2-12,38)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 @x1)
        ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
        (exists ((@x6 Term))
         (! (and
           (HasType @x6 @x3)
           ;; def=FStar.Functions.fsti(12,30-12,38); use=FStar.Functions.fsti(12,30-12,38)
           (= (ApplyTT @x4 @x6) @x5))
          :qid l_quant_interp_665d8c7b6ac39d7a71f1771338a9dc97.2)))
       :qid l_quant_interp_665d8c7b6ac39d7a71f1771338a9dc97.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x1 @u0 @u2 @x3 @x4))))
    :qid l_quant_interp_665d8c7b6ac39d7a71f1771338a9dc97))
  :named l_quant_interp_665d8c7b6ac39d7a71f1771338a9dc97))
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
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x3 @u2))
      ;; def=Prims.fst(632,63-632,76); use=Prims.fst(632,63-632,76)
      (exists ((@x4 Term))
       (! (and
         (HasType @x4 @x3)
         ;; def=Prims.fst(632,73-632,76); use=Prims.fst(632,73-632,76)
         (Valid
          ;; def=Prims.fst(632,73-632,76); use=Prims.fst(632,73-632,76)
          (ApplyTT @x1 @x4)))
        :qid refinement_interpretation_Tm_refine_6f7ed314c16302398e68803a14017f08.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_6f7ed314c16302398e68803a14017f08))
  :named refinement_interpretation_Tm_refine_6f7ed314c16302398e68803a14017f08))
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
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
; refinement kinding
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6f7ed314c16302398e68803a14017f08))
  :named refinement_kinding_Tm_refine_6f7ed314c16302398e68803a14017f08))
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
;;; Fact-ids: Name FStar.Functions.is_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(14,4-14,10); use=FStar.Functions.fsti(14,4-14,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType (FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Functions.is_bij))
  :named typing_FStar.Functions.is_bij))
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
;;; Fact-ids: Name FStar.Functions.is_inverse_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(24,4-24,17); use=FStar.Functions.fsti(24,4-24,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x2 @u1 @u0))
      (HasType @x5 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType (FStar.Functions.is_inverse_of @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.Functions.is_inverse_of @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Functions.is_inverse_of))
  :named typing_FStar.Functions.is_inverse_of))
; free var typing
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(11,4-11,11); use=FStar.Functions.fsti(11,4-11,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType (FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Functions.is_surj))
  :named typing_FStar.Functions.is_surj))
; free var typing
;;; Fact-ids: Name FStar.IndefiniteDescription.indefinite_description_ghost; Namespace FStar.IndefiniteDescription
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,4-29,32); use=FStar.IndefiniteDescription.fsti(29,4-29,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1)))
     (HasType
      (FStar.IndefiniteDescription.indefinite_description_ghost @u0 @x1 @x2)
      (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x2 @x1)))
    :pattern ((FStar.IndefiniteDescription.indefinite_description_ghost @u0 @x1 @x2))
    :qid typing_FStar.IndefiniteDescription.indefinite_description_ghost))
  :named typing_FStar.IndefiniteDescription.indefinite_description_ghost))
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
; typing_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x0 @u1 @u2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x0 @u1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2))
  :named typing_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2))
; typing_Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,2-12,38); use=FStar.Functions.fsti(12,2-12,38)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x0 @u1 @u2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591))
  :named typing_Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591))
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
; typing_Tm_abs_d74eb59ccc664597813572c870b6c41a
;;; Fact-ids: Name FStar.Functions.is_inverse_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(25,2-25,28); use=FStar.Functions.fsti(25,2-25,28)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d74eb59ccc664597813572c870b6c41a @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_d74eb59ccc664597813572c870b6c41a @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d74eb59ccc664597813572c870b6c41a))
  :named typing_Tm_abs_d74eb59ccc664597813572c870b6c41a))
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
(declare-fun uu___97 () Universe)
; universe local constant
(declare-fun uu___98 () Universe)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(24,22-24,37); use=FStar.Functions.fst(22,28-33,4)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e))
  :named refinement_kinding_Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(24,22-24,37); use=FStar.Functions.fst(22,28-33,4)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x6)
      ;; def=FStar.Functions.fst(24,27-24,35); use=FStar.Functions.fst(22,28-33,4)
      (= (ApplyTT @x4 @x1) @x5)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e))
  :named refinement_interpretation_Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e))
; haseq for Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(24,22-24,37); use=FStar.Functions.fst(22,28-33,4)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u1 (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u1 @x4)))
    :pattern
     ((Valid (Prims.hasEq @u1 (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_56d5dc9f2620c9cb8f2422c897b8168e))
  :named haseqTm_refine_56d5dc9f2620c9cb8f2422c897b8168e))
; y: b -> Prims.GTot (x: a{f x == y})
(declare-fun Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 (Term Universe Universe Term Term) Term)
; kinding_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(22,23-24,37); use=FStar.Functions.fst(22,28-33,4)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 @x0 @u1 @u2 @x3 @x4)
     (Tm_type (U_max @u2 @u1)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 @x0 @u1 @u2 @x3 @x4)
       (Tm_type (U_max @u2 @u1))))
    :qid kinding_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87))
  :named kinding_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(22,23-24,37); use=FStar.Functions.fst(22,28-33,4)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 @x2 @u3 @u4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 @x2 @u3 @u4 @x5 @x6)))
    :qid FStar.Functions_pre_typing_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87))
  :named FStar.Functions_pre_typing_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87))
; interpretation_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(22,23-24,37); use=FStar.Functions.fst(22,28-33,4)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 @x1 @u2 @u3 @x4 @x5))
     ;; def=FStar.Functions.fst(22,23-24,37); use=FStar.Functions.fst(22,28-33,4)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x1)
        (HasType (ApplyTT @x0 @x6) (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u2 @u3 @x4 @x6 @x5)))
       :pattern ((ApplyTT @x0 @x6))
       :qid FStar.Functions_interpretation_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 @x1 @u2 @u3 @x4 @x5)))
    :qid FStar.Functions_interpretation_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87))
  :named FStar.Functions_interpretation_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87))
(declare-fun Tm_refine_e389bf60876f06d94871906ff550376d (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(29,18-29,49); use=FStar.Functions.fst(22,28-33,4)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e389bf60876f06d94871906ff550376d @u0 @u1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e389bf60876f06d94871906ff550376d @u0 @u1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e389bf60876f06d94871906ff550376d))
  :named refinement_kinding_Tm_refine_e389bf60876f06d94871906ff550376d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(29,18-29,49); use=FStar.Functions.fst(22,28-33,4)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e389bf60876f06d94871906ff550376d @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Functions.fst(22,28-33,4)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Functions.fst(22,28-33,4)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.Functions.fst(29,24-29,49); use=FStar.Functions.fst(22,28-33,4)
           (exists ((@x8 Term))
            (! (and
              (HasType @x8 @x4)
              ;; def=FStar.Functions.fst(29,39-29,48); use=FStar.Functions.fst(22,28-33,4)
              (= (ApplyTT @x5 @x8) @x6))
             :qid refinement_interpretation_Tm_refine_e389bf60876f06d94871906ff550376d.2)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Functions.fst(22,28-33,4)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Functions.fst(22,28-33,4)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_e389bf60876f06d94871906ff550376d.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e389bf60876f06d94871906ff550376d @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e389bf60876f06d94871906ff550376d))
  :named refinement_interpretation_Tm_refine_e389bf60876f06d94871906ff550376d))
; haseq for Tm_refine_e389bf60876f06d94871906ff550376d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(29,18-29,49); use=FStar.Functions.fst(22,28-33,4)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e389bf60876f06d94871906ff550376d @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e389bf60876f06d94871906ff550376d @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e389bf60876f06d94871906ff550376d))
  :named haseqTm_refine_e389bf60876f06d94871906ff550376d))
; x: a -> Lemma (ensures exists (y: b). any_result y == x)
(declare-fun Tm_arrow_fd4ffb278d95becbb191f1f794b6a336 (Term Universe Universe Term Term) Term)
; kinding_Tm_arrow_fd4ffb278d95becbb191f1f794b6a336
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(22,20-29,49); use=FStar.Functions.fst(22,28-33,4)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_fd4ffb278d95becbb191f1f794b6a336 @x0 @u1 @u2 @x3 @x4) (Tm_type @u2))
    :pattern
     ((HasType (Tm_arrow_fd4ffb278d95becbb191f1f794b6a336 @x0 @u1 @u2 @x3 @x4) (Tm_type @u2)))
    :qid kinding_Tm_arrow_fd4ffb278d95becbb191f1f794b6a336))
  :named kinding_Tm_arrow_fd4ffb278d95becbb191f1f794b6a336))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(22,20-29,49); use=FStar.Functions.fst(22,28-33,4)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fd4ffb278d95becbb191f1f794b6a336 @x2 @u3 @u4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fd4ffb278d95becbb191f1f794b6a336 @x2 @u3 @u4 @x5 @x6)))
    :qid FStar.Functions_pre_typing_Tm_arrow_fd4ffb278d95becbb191f1f794b6a336))
  :named FStar.Functions_pre_typing_Tm_arrow_fd4ffb278d95becbb191f1f794b6a336))
; interpretation_Tm_arrow_fd4ffb278d95becbb191f1f794b6a336
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(22,20-29,49); use=FStar.Functions.fst(22,28-33,4)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fd4ffb278d95becbb191f1f794b6a336 @x1 @u2 @u3 @x4 @x5))
     (and
      ;; def=FStar.Functions.fst(22,20-29,49); use=FStar.Functions.fst(22,28-33,4)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType (ApplyTT @x0 @x6) (Tm_refine_e389bf60876f06d94871906ff550376d @u2 @u3 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Functions_interpretation_Tm_arrow_fd4ffb278d95becbb191f1f794b6a336.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fd4ffb278d95becbb191f1f794b6a336 @x1 @u2 @u3 @x4 @x5)))
    :qid FStar.Functions_interpretation_Tm_arrow_fd4ffb278d95becbb191f1f794b6a336))
  :named FStar.Functions_interpretation_Tm_arrow_fd4ffb278d95becbb191f1f794b6a336))






(declare-fun Tm_abs_e5b5a50f68d05f9a1adb070d347c1017 (Term Universe Universe Term Term) Term)
; typing_Tm_abs_e5b5a50f68d05f9a1adb070d347c1017
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(25,4-26,29); use=FStar.Functions.fst(25,4-26,29)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_e5b5a50f68d05f9a1adb070d347c1017 @x0 @u1 @u2 @x3 @x4)
     (Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 @x0 @u1 @u2 @x3 @x4))
    :pattern ((Tm_abs_e5b5a50f68d05f9a1adb070d347c1017 @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_e5b5a50f68d05f9a1adb070d347c1017))
  :named typing_Tm_abs_e5b5a50f68d05f9a1adb070d347c1017))
; interpretation_Tm_abs_e5b5a50f68d05f9a1adb070d347c1017
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(25,4-26,29); use=FStar.Functions.fst(25,4-26,29)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_e5b5a50f68d05f9a1adb070d347c1017 @x1 @u2 @u3 @x4 @x5) @x0)
     (FStar.IndefiniteDescription.indefinite_description_ghost
      @u3
      @x5
      (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x5 @u3 @u2 @x1 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_e5b5a50f68d05f9a1adb070d347c1017 @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_e5b5a50f68d05f9a1adb070d347c1017))
  :named interpretation_Tm_abs_e5b5a50f68d05f9a1adb070d347c1017))






; Encoding query formula : forall (a: Type) (b: Type) (f: (_: a -> Prims.GTot b)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (_: b -> Prims.GTot a)).
;     FStar.Functions.is_bij f /\
;     (forall (pure_result: (_: b -> Prims.GTot a)).
;         FStar.Functions.is_bij pure_result /\ FStar.Functions.is_inverse_of pure_result f /\
;         FStar.Functions.is_inverse_of f pure_result ==>
;         p pure_result) ==>
;     (forall (y: b). (* - Could not prove post-condition *) exists (x: a). f x == y) /\
;     (forall (any_result: (y: b -> Prims.GTot (x: a{f x == y}))).
;         (fun y ->
;             FStar.IndefiniteDescription.indefinite_description_ghost a (fun x -> f x == y)
;             <:
;             Prims.GTot (x: a{f x == y})) ==
;         any_result ==>
;         (forall (x: a).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post Prims.unit).
;               (forall (pure_result: Prims.unit).
;                   (exists (y: b). any_result y == x) ==> p pure_result) ==>
;               any_result (f x) == x /\
;               (forall (pure_result: Prims.unit). any_result (f x) == x ==> p pure_result)) /\
;         (forall (any_result:
;             (x: a -> FStar.Pervasives.Lemma (ensures exists (y: b). any_result y == x)))
;             (pure_result: Prims.unit).
;             (forall (x: a). exists (y: b). any_result y == x) ==>
;             (forall (any_result: (_: b -> Prims.GTot a)).
;                 any_result ==
;                 (fun y ->
;                     FStar.IndefiniteDescription.indefinite_description_ghost a (fun x -> f x == y)
;                     <:
;                     Prims.GTot (x: a{f x == y})) ==>
;                 (forall (return_val: (_: b -> Prims.GTot a)).
;                     return_val == any_result ==> p return_val))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inverse_of_bij’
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
       (HasType @x0 (Tm_type uu___97))
       (HasType @x1 (Tm_type uu___98))
       (HasType @x2 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 uu___97 uu___98)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType
           @x3
           (Prims.pure_post
            (U_max uu___97 uu___98)
            (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x0 uu___98 uu___97)))
          ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fst(22,28-33,4)
          (Valid
           ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fst(22,28-33,4)
           (FStar.Functions.is_bij uu___97 uu___98 @x0 @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Functions.fst(22,28-33,4)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or
               label_1
               (HasType
                @x4
                (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x0 uu___98 uu___97)))
              ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Functions.fst(22,28-33,4)
              (or
               label_2
               ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Functions.fst(22,28-33,4)
               (Valid
                ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Functions.fst(22,28-33,4)
                (FStar.Functions.is_bij uu___98 uu___97 @x1 @x0 @x4)))
              ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Functions.fst(22,28-33,4)
              (or
               label_3
               ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Functions.fst(22,28-33,4)
               (Valid
                ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Functions.fst(22,28-33,4)
                (FStar.Functions.is_inverse_of uu___97 uu___98 @x0 @x1 @x4 @x2)))
              ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Functions.fst(22,28-33,4)
              (or
               label_4
               ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Functions.fst(22,28-33,4)
               (Valid
                ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Functions.fst(22,28-33,4)
                (FStar.Functions.is_inverse_of uu___98 uu___97 @x1 @x0 @x2 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(22,28-33,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(22,28-33,4)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(22,28-33,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(22,28-33,4)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Functions.fst(22,28-33,4)
         (and
          ;; def=FStar.Functions.fst(22,28-33,4); use=FStar.Functions.fst(22,28-33,4)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 @x1)
             ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=FStar.Functions.fst(26,20-26,28)
             (or
              label_5
              ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=FStar.Functions.fst(26,20-26,28)
              (exists ((@x5 Term))
               (! (and
                 (HasType @x5 @x0)
                 ;; def=FStar.Functions.fst(26,20-26,28); use=FStar.Functions.fst(26,20-26,28)
                 (= (ApplyTT @x2 @x5) @x4))
                :qid @query.4))))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(22,28-33,4)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType
               @x4
               (Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 @x1 uu___98 uu___97 @x2 @x0))
              ;; def=FStar.Functions.fst(24,6-26,29); use=FStar.Functions.fst(24,6-26,29)
              (= (Tm_abs_e5b5a50f68d05f9a1adb070d347c1017 @x1 uu___98 uu___97 @x2 @x0) @x4))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Functions.fst(22,28-33,4)
             (and
              ;; def=FStar.Functions.fst(22,28-33,4); use=FStar.Functions.fst(22,28-33,4)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 @x0)
                 ;; def=Prims.fst(373,4-373,44); use=FStar.Functions.fst(22,28-33,4)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Functions.fst(30,4-30,26)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (or label_6 (HasType @x7 Prims.unit))
                         ;; def=FStar.Functions.fst(29,24-29,49); use=FStar.Functions.fst(30,4-30,26)
                         (or
                          label_7
                          ;; def=FStar.Functions.fst(29,24-29,49); use=FStar.Functions.fst(30,4-30,26)
                          (exists ((@x8 Term))
                           (! (and
                             (HasType @x8 @x1)
                             ;; def=FStar.Functions.fst(29,39-29,48); use=FStar.Functions.fst(30,4-30,26)
                             (= (ApplyTT @x4 @x8) @x5))
                            :qid @query.9))))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(30,4-30,26)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(30,4-30,26)
                         (ApplyTT @x6 @x7)))
                       :pattern
                        (;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(30,4-30,26)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(30,4-30,26)
                          (ApplyTT @x6 @x7)))
                       :qid @query.8)))
                    ;; def=Prims.fst(409,29-409,97); use=FStar.Functions.fst(30,4-30,26)
                    (and
                     ;; def=FStar.Functions.fst(30,11-30,26); use=FStar.Functions.fst(30,11-30,26)
                     (or
                      label_8
                      ;; def=FStar.Functions.fst(30,11-30,26); use=FStar.Functions.fst(30,11-30,26)
                      (= (ApplyTT @x4 (ApplyTT @x2 @x5)) @x5))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Functions.fst(30,4-30,26)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.unit)
                         ;; def=FStar.Functions.fst(30,11-30,26); use=FStar.Functions.fst(30,4-30,10)
                         (= (ApplyTT @x4 (ApplyTT @x2 @x5)) @x5))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(30,4-30,26)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(30,4-30,26)
                         (ApplyTT @x6 @x7)))
                       :qid @query.10))))
                   :qid @query.7)))
                :qid @query.6))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(22,28-33,4)
              (forall ((@x5 Term))
               (! (implies
                 (HasType
                  @x5
                  (Tm_arrow_fd4ffb278d95becbb191f1f794b6a336 @x0 uu___98 uu___97 @x1 @x4))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Functions.fst(32,12-32,24)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.unit)
                     ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Functions.fst(32,12-32,24)
                     (forall ((@x7 Term))
                      (! (implies
                        (HasType @x7 @x0)
                        ;; def=FStar.Functions.fst(29,24-29,49); use=FStar.Functions.fst(32,12-32,24)
                        (exists ((@x8 Term))
                         (! (and
                           (HasType @x8 @x1)
                           ;; def=FStar.Functions.fst(29,39-29,48); use=FStar.Functions.fst(32,12-32,24)
                           (= (ApplyTT @x4 @x8) @x7))
                          :qid @query.14)))
                       :qid @query.13)))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(22,28-33,4)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType
                         @x7
                         (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x0 uu___98 uu___97))
                        ;; def=FStar.Functions.fst(22,20-33,4); use=FStar.Functions.fst(22,28-33,4)
                        (= @x7 (Tm_abs_e5b5a50f68d05f9a1adb070d347c1017 @x1 uu___98 uu___97 @x2 @x0)))
                       ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType
                            @x8
                            (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x0 uu___98 uu___97))
                           ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                           (= @x8 @x7))
                          ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                          (Valid
                           ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                           (ApplyTT @x3 @x8)))
                         :qid @query.16)))
                      :qid @query.15)))
                   :qid @query.12)))
                :qid @query.11))))
            :qid @query.5))))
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

; QUERY ID: (FStar.Functions.inverse_of_bij, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Functions.image_of (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.in_image (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.Functions.inverse_of_bij (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.inverse_of_bij@tok (Universe Universe) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.t2b (Term) Term)
(declare-fun Tm_abs_e5b5a50f68d05f9a1adb070d347c1017 (Term Universe Universe Term Term) Term)
; f: (_: a -> Prims.GTot b) -> Ghost (_: b -> Prims.GTot a)
(declare-fun Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868 (Universe Universe) Term)
; y: b -> Prims.GTot (x: a{f x == y})
(declare-fun Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 (Term Universe Universe Term Term) Term)
(declare-fun Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_0a072959e7be7be61159772bf968ea07 (Term) Term)
(declare-fun Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 (Universe Universe Term Term Term) Term)
; interpretation_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(45,36-45,47)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868 @u1 @u2))
     (and
      ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(45,36-45,47)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fst(22,4-22,18)
          (Valid
           ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fst(22,4-22,18)
           (FStar.Functions.is_bij @u1 @u2 @x3 @x4 @x5))
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x4 @u1 @u2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u2 @u1 @x4 @x3 @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Functions_interpretation_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868.1))
      (IsTotFun @x0)
      ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(45,36-45,47)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Functions_interpretation_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868.2))
      ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(45,36-45,47)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Functions_interpretation_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868 @u1 @u2)))
    :qid FStar.Functions_interpretation_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868))
  :named FStar.Functions_interpretation_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868))
; interpretation_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fst(22,23-24,37); use=FStar.Functions.fst(24,12-24,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 @x1 @u2 @u3 @x4 @x5))
     ;; def=FStar.Functions.fst(22,23-24,37); use=FStar.Functions.fst(24,12-24,37)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x1)
        (HasType (ApplyTT @x0 @x6) (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u2 @u3 @x4 @x6 @x5)))
       :pattern ((ApplyTT @x0 @x6))
       :qid FStar.Functions_interpretation_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 @x1 @u2 @u3 @x4 @x5)))
    :qid FStar.Functions_interpretation_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87))
  :named FStar.Functions_interpretation_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87))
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
; Equation for FStar.Functions.in_image
;;; Fact-ids: Name FStar.Functions.in_image; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(17,4-17,12); use=FStar.Functions.fsti(17,4-17,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5)
     (Prims.l_Exists @u0 @x2 (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x2 @u0 @u1 @x3 @x4 @x5)))
    :pattern ((FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.Functions.in_image))
  :named defn_equation_FStar.Functions.in_image))
; Equation for FStar.Functions.image_of
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(20,4-20,12); use=FStar.Functions.fsti(20,4-20,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.image_of @u0 @u1 @x2 @x3 @x4)
     (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Functions.image_of @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Functions.image_of))
  :named equation_FStar.Functions.image_of))
; Equation for FStar.Functions.in_image
;;; Fact-ids: Name FStar.Functions.in_image; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(17,4-17,12); use=FStar.Functions.fsti(17,4-17,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=FStar.Functions.fsti(18,2-18,24); use=FStar.Functions.fsti(18,2-18,24)
     (exists ((@x6 Term))
      (! (and
        (HasType @x6 @x2)
        ;; def=FStar.Functions.fsti(18,16-18,24); use=FStar.Functions.fsti(18,16-18,24)
        (= (ApplyTT @x4 @x6) @x5))
       :qid equation_FStar.Functions.in_image.1)))
    :pattern ((FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Functions.in_image))
  :named equation_FStar.Functions.in_image))
; Equation for FStar.Functions.inverse_of_bij
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fst(22,4-22,18); use=FStar.Functions.fst(22,4-22,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4)
     (Tm_abs_e5b5a50f68d05f9a1adb070d347c1017 @x3 @u1 @u0 @x4 @x2))
    :pattern ((FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Functions.inverse_of_bij))
  :named equation_FStar.Functions.inverse_of_bij))
; function token typing
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fst(22,4-22,18); use=FStar.Functions.fst(22,4-22,18)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Functions.inverse_of_bij@tok @u0 @u1)
     (Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868 @u0 @u1))
    :pattern ((FStar.Functions.inverse_of_bij@tok @u0 @u1))
    :qid function_token_typing_FStar.Functions.inverse_of_bij))
  :named function_token_typing_FStar.Functions.inverse_of_bij))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; haseq for Tm_refine_0752e98a8041d3bde6eb1d7475f31a97
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(46,11-46,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u0 @u1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_0752e98a8041d3bde6eb1d7475f31a97))
  :named haseqTm_refine_0752e98a8041d3bde6eb1d7475f31a97))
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
; haseq for Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fst(24,22-24,37); use=FStar.Functions.fst(24,22-24,37)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u1 (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u1 @x4)))
    :pattern
     ((Valid (Prims.hasEq @u1 (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_56d5dc9f2620c9cb8f2422c897b8168e))
  :named haseqTm_refine_56d5dc9f2620c9cb8f2422c897b8168e))
; haseq for Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(21,2-21,19); use=FStar.Functions.fsti(21,2-21,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u1 (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u1 @x3)))
    :pattern
     ((Valid (Prims.hasEq @u1 (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
  :named haseqTm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
; interpretation_Tm_abs_e5b5a50f68d05f9a1adb070d347c1017
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fst(25,4-26,29); use=FStar.Functions.fst(25,4-26,29)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_e5b5a50f68d05f9a1adb070d347c1017 @x1 @u2 @u3 @x4 @x5) @x0)
     (FStar.IndefiniteDescription.indefinite_description_ghost
      @u3
      @x5
      (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x5 @u3 @u2 @x1 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_e5b5a50f68d05f9a1adb070d347c1017 @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_e5b5a50f68d05f9a1adb070d347c1017))
  :named interpretation_Tm_abs_e5b5a50f68d05f9a1adb070d347c1017))
; kinding_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(45,36-45,47)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868))
  :named kinding_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868))
; kinding_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fst(22,23-24,37); use=FStar.Functions.fst(24,12-24,37)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 @x0 @u1 @u2 @x3 @x4)
     (Tm_type (U_max @u1 @u2)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 @x0 @u1 @u2 @x3 @x4)
       (Tm_type (U_max @u1 @u2))))
    :qid kinding_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87))
  :named kinding_Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87))
; refinement_interpretation
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(46,11-46,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x4 @x5 @u2 @u3))
      ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Functions.fst(22,4-22,18)
      (Valid
       ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Functions.fst(22,4-22,18)
       (FStar.Functions.is_bij @u2 @u3 @x4 @x5 @x1))
      ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Functions.fst(22,4-22,18)
      (Valid
       ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Functions.fst(22,4-22,18)
       (FStar.Functions.is_inverse_of @u3 @u2 @x5 @x4 @x1 @x6))
      ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Functions.fst(22,4-22,18)
      (Valid
       ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Functions.fst(22,4-22,18)
       (FStar.Functions.is_inverse_of @u2 @u3 @x4 @x5 @x6 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_0752e98a8041d3bde6eb1d7475f31a97))
  :named refinement_interpretation_Tm_refine_0752e98a8041d3bde6eb1d7475f31a97))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fst(24,22-24,37); use=FStar.Functions.fst(24,22-24,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x6)
      ;; def=FStar.Functions.fst(24,27-24,35); use=FStar.Functions.fst(24,27-24,35)
      (= (ApplyTT @x4 @x1) @x5)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e))
  :named refinement_interpretation_Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e))
; refinement_interpretation
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(21,2-21,19); use=FStar.Functions.fsti(21,2-21,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Functions.fsti(21,6-21,18)
      (Valid
       ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Functions.fsti(21,6-21,18)
       (FStar.Functions.in_image @u2 @u3 @x4 @x5 @x6 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
  :named refinement_interpretation_Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
; refinement kinding
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(46,11-46,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_0752e98a8041d3bde6eb1d7475f31a97))
  :named refinement_kinding_Tm_refine_0752e98a8041d3bde6eb1d7475f31a97))
; refinement kinding
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
  :named refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
; refinement kinding
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fst(24,22-24,37); use=FStar.Functions.fst(24,22-24,37)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e))
  :named refinement_kinding_Tm_refine_56d5dc9f2620c9cb8f2422c897b8168e))
; refinement kinding
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(21,2-21,19); use=FStar.Functions.fsti(21,2-21,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
  :named refinement_kinding_Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
; Name-token correspondence
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fst(22,4-22,18); use=FStar.Functions.fst(22,4-22,18)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Functions.fst(22,4-22,18); use=FStar.Functions.fst(22,4-22,18)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Functions.inverse_of_bij@tok @u0 @u1) @x2) @x3) @x4)
       (FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (FStar.Functions.inverse_of_bij@tok @u0 @u1) @x2) @x3) @x4))
      :pattern ((FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Functions.inverse_of_bij.1))
    :pattern ((FStar.Functions.inverse_of_bij@tok @u0 @u1))
    :qid token_correspondence_FStar.Functions.inverse_of_bij))
  :named token_correspondence_FStar.Functions.inverse_of_bij))
; free var typing
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(20,4-20,12); use=FStar.Functions.fsti(20,4-20,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType (FStar.Functions.image_of @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :pattern ((FStar.Functions.image_of @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Functions.image_of))
  :named typing_FStar.Functions.image_of))
; free var typing
;;; Fact-ids: Name FStar.Functions.in_image; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(17,4-17,12); use=FStar.Functions.fsti(17,4-17,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1))
      (HasType @x5 @x3))
     (HasType (FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Functions.in_image))
  :named typing_FStar.Functions.in_image))
; free var typing
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fst(22,4-22,18); use=FStar.Functions.fst(22,4-22,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fst(22,4-22,18)
      (Valid
       ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fst(22,4-22,18)
       (FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4))
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType
      (FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4)
      (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u1 @u0 @x3 @x2 @x4)))
    :pattern ((FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Functions.inverse_of_bij))
  :named typing_FStar.Functions.inverse_of_bij))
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
; typing_Tm_abs_e5b5a50f68d05f9a1adb070d347c1017
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fst(25,4-26,29); use=FStar.Functions.fst(25,4-26,29)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_e5b5a50f68d05f9a1adb070d347c1017 @x0 @u1 @u2 @x3 @x4)
     (Tm_ghost_arrow_f7282599d07ffd5e6765dc6d7b5cfc87 @x0 @u1 @u2 @x3 @x4))
    :pattern ((Tm_abs_e5b5a50f68d05f9a1adb070d347c1017 @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_e5b5a50f68d05f9a1adb070d347c1017))
  :named typing_Tm_abs_e5b5a50f68d05f9a1adb070d347c1017))
(push) ;; push{1
; universe local constant
(declare-fun uu___96 () Universe)
; universe local constant
(declare-fun uu___97 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f (Universe Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fsti(52,31-52,58); use=FStar.Functions.fst(35,4-35,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f))
  :named refinement_kinding_Tm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fsti(52,31-52,58); use=FStar.Functions.fst(35,4-35,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x4 @x5 @u2 @u3))
      ;; def=FStar.Functions.fsti(52,48-52,56); use=FStar.Functions.fst(35,4-35,18)
      (Valid
       ;; def=FStar.Functions.fsti(52,48-52,56); use=FStar.Functions.fst(35,4-35,18)
       (FStar.Functions.is_inj @u2 @u3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f))
  :named refinement_interpretation_Tm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f))
; haseq for Tm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fsti(52,31-52,58); use=FStar.Functions.fst(35,4-35,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f @u0 @u1 @x2 @x3)))
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f))
  :named haseqTm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f))

; _: a -> Prims.GTot (image_of f)
(declare-fun Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b (Term Universe Universe Term Term) Term)
; kinding_Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(35,20-37,33); use=FStar.Functions.fst(35,32-46,3)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b @x0 @u1 @u2 @x3 @x4)
     (Tm_type (U_max @u1 @u2)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b @x0 @u1 @u2 @x3 @x4)
       (Tm_type (U_max @u1 @u2))))
    :qid kinding_Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b))
  :named kinding_Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(35,20-37,33); use=FStar.Functions.fst(35,32-46,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b @x2 @u3 @u4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b @x2 @u3 @u4 @x5 @x6)))
    :qid FStar.Functions_pre_typing_Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b))
  :named FStar.Functions_pre_typing_Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b))
; interpretation_Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(35,20-37,33); use=FStar.Functions.fst(35,32-46,3)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b @x1 @u2 @u3 @x4 @x5))
     ;; def=FStar.Functions.fst(35,20-37,33); use=FStar.Functions.fst(35,32-46,3)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x1)
        (HasType (ApplyTT @x0 @x6) (FStar.Functions.image_of @u2 @u3 @x1 @x4 @x5)))
       :pattern ((ApplyTT @x0 @x6))
       :qid FStar.Functions_interpretation_Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b @x1 @u2 @u3 @x4 @x5)))
    :qid FStar.Functions_interpretation_Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b))
  :named FStar.Functions_interpretation_Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b))
; _: image_of f -> Prims.GTot a
(declare-fun Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54 (Universe Universe Term Term Term) Term)
; kinding_Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(35,20-38,49); use=FStar.Functions.fst(35,32-46,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54 @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54 @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54))
  :named kinding_Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(35,20-38,49); use=FStar.Functions.fst(35,32-46,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54 @u2 @u3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54 @u2 @u3 @x4 @x5 @x6)))
    :qid FStar.Functions_pre_typing_Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54))
  :named FStar.Functions_pre_typing_Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54))
; interpretation_Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(35,20-38,49); use=FStar.Functions.fst(35,32-46,3)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54 @u1 @u2 @x3 @x4 @x5))
     ;; def=FStar.Functions.fst(35,20-38,49); use=FStar.Functions.fst(35,32-46,3)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 (FStar.Functions.image_of @u1 @u2 @x3 @x4 @x5))
        (HasType (ApplyTT @x0 @x6) @x3))
       :pattern ((ApplyTT @x0 @x6))
       :qid FStar.Functions_interpretation_Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54 @u1 @u2 @x3 @x4 @x5)))
    :qid FStar.Functions_interpretation_Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54))
  :named FStar.Functions_interpretation_Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54))
(declare-fun Tm_refine_067f8b88109657e1abc828f384669706 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=FStar.Functions.fst(42,6-44,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_067f8b88109657e1abc828f384669706 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_067f8b88109657e1abc828f384669706 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_067f8b88109657e1abc828f384669706))
  :named refinement_kinding_Tm_refine_067f8b88109657e1abc828f384669706))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=FStar.Functions.fst(42,6-44,14)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_067f8b88109657e1abc828f384669706 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Prims.fst(636,47-636,55); use=FStar.Functions.fst(42,6-44,14)
      (iff
       ;; def=Prims.fst(636,38-636,39); use=FStar.Functions.fst(42,6-44,14)
       (BoxBool_proj_0 @x1)
       ;; def=FStar.Functions.fst(42,9-42,21); use=FStar.Functions.fst(42,6-44,14)
       (Valid
        ;; def=FStar.Functions.fst(42,9-42,21); use=FStar.Functions.fst(42,6-44,14)
        (FStar.Functions.in_image @u2 @u3 @x4 @x5 @x6 @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_067f8b88109657e1abc828f384669706 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_067f8b88109657e1abc828f384669706))
  :named refinement_interpretation_Tm_refine_067f8b88109657e1abc828f384669706))
; haseq for Tm_refine_067f8b88109657e1abc828f384669706
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=FStar.Functions.fst(42,6-44,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_067f8b88109657e1abc828f384669706 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_067f8b88109657e1abc828f384669706 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_067f8b88109657e1abc828f384669706))
  :named haseqTm_refine_067f8b88109657e1abc828f384669706))




(declare-fun Tm_abs_248b3fde35111f1bb1dbcf3f9fea6423 (Term Universe Universe Term Term) Term)
; typing_Tm_abs_248b3fde35111f1bb1dbcf3f9fea6423
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(37,45-37,48); use=FStar.Functions.fst(37,45-37,48)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_248b3fde35111f1bb1dbcf3f9fea6423 @x0 @u1 @u2 @x3 @x4)
     (Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b @x0 @u1 @u2 @x3 @x4))
    :pattern ((Tm_abs_248b3fde35111f1bb1dbcf3f9fea6423 @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_248b3fde35111f1bb1dbcf3f9fea6423))
  :named typing_Tm_abs_248b3fde35111f1bb1dbcf3f9fea6423))
; interpretation_Tm_abs_248b3fde35111f1bb1dbcf3f9fea6423
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(37,45-37,48); use=FStar.Functions.fst(37,45-37,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_248b3fde35111f1bb1dbcf3f9fea6423 @x1 @u2 @u3 @x4 @x5) @x0)
     (ApplyTT @x5 @x0))
    :pattern ((ApplyTT (Tm_abs_248b3fde35111f1bb1dbcf3f9fea6423 @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_248b3fde35111f1bb1dbcf3f9fea6423))
  :named interpretation_Tm_abs_248b3fde35111f1bb1dbcf3f9fea6423))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Functions.inverse_of_bij@tok @u0 @u1) @x2) @x3) @x4))
    :pattern ((FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_302f0baa7a8e4511cde243f852c87f3a))
  :named @kick_partial_app_302f0baa7a8e4511cde243f852c87f3a))

(declare-fun Tm_abs_d381ac59c86a3f796c245a6adc296f6b (Term Term Universe Universe Term Term) Term)
; typing_Tm_abs_d381ac59c86a3f796c245a6adc296f6b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(42,6-44,14); use=FStar.Functions.fst(42,6-44,14)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_d381ac59c86a3f796c245a6adc296f6b @x0 @x1 @u2 @u3 @x4 @x5)
     (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_d381ac59c86a3f796c245a6adc296f6b @x0 @x1 @u2 @u3 @x4 @x5))
    :qid typing_Tm_abs_d381ac59c86a3f796c245a6adc296f6b))
  :named typing_Tm_abs_d381ac59c86a3f796c245a6adc296f6b))
; interpretation_Tm_abs_d381ac59c86a3f796c245a6adc296f6b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(42,6-44,14); use=FStar.Functions.fst(42,6-44,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_d381ac59c86a3f796c245a6adc296f6b @x1 @x2 @u3 @u4 @x5 @x6) @x0)
     (let ((@lb7 (Prims.t2b (FStar.Functions.in_image @u4 @u3 @x2 @x1 @x5 @x0))))
      (ite
       (= @lb7 (BoxBool true))
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Functions.inverse_of_bij@tok @u4 @u3) @x2)
          (FStar.Functions.image_of @u4 @u3 @x2 @x1 @x5))
         (Tm_abs_248b3fde35111f1bb1dbcf3f9fea6423 @x2 @u4 @u3 @x1 @x5))
        @x0)
       @x6)))
    :pattern ((ApplyTT (Tm_abs_d381ac59c86a3f796c245a6adc296f6b @x1 @x2 @u3 @u4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_d381ac59c86a3f796c245a6adc296f6b))
  :named interpretation_Tm_abs_d381ac59c86a3f796c245a6adc296f6b))

(declare-fun
 Tm_abs_ac939ef6dbd57337a5a7e4e1a99feb67
 (Term Term Universe Universe Term Term Term)
 Term)
; typing_Tm_abs_ac939ef6dbd57337a5a7e4e1a99feb67
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(42,6-44,14); use=FStar.Functions.fst(42,6-44,14)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_ac939ef6dbd57337a5a7e4e1a99feb67 @x0 @x1 @u2 @u3 @x4 @x5 @x6)
     (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_ac939ef6dbd57337a5a7e4e1a99feb67 @x0 @x1 @u2 @u3 @x4 @x5 @x6))
    :qid typing_Tm_abs_ac939ef6dbd57337a5a7e4e1a99feb67))
  :named typing_Tm_abs_ac939ef6dbd57337a5a7e4e1a99feb67))
; interpretation_Tm_abs_ac939ef6dbd57337a5a7e4e1a99feb67
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(42,6-44,14); use=FStar.Functions.fst(42,6-44,14)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_ac939ef6dbd57337a5a7e4e1a99feb67 @x1 @x2 @u3 @u4 @x5 @x6 @x7) @x0)
     (let ((@lb8 (Prims.t2b (FStar.Functions.in_image @u4 @u3 @x2 @x1 @x7 @x0))))
      (ite (= @lb8 (BoxBool true)) (ApplyTT @x5 @x0) @x6)))
    :pattern ((ApplyTT (Tm_abs_ac939ef6dbd57337a5a7e4e1a99feb67 @x1 @x2 @u3 @u4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_ac939ef6dbd57337a5a7e4e1a99feb67))
  :named interpretation_Tm_abs_ac939ef6dbd57337a5a7e4e1a99feb67))



; Encoding query formula : forall (a: Type) (b: Type) (f: (_: a -> Prims.GTot b){FStar.Functions.is_inj f}) (def: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (_: b -> Prims.GTot a)).
;     FStar.Functions.is_inj f /\
;     (forall (pure_result: (_: b -> Prims.GTot a)).
;         FStar.Functions.is_surj pure_result /\ FStar.Functions.is_inverse_of pure_result f ==>
;         p pure_result) ==>
;     (forall (x: a).
;         (* - Could not prove post-condition *)
;         forall (any_result: b). f x == any_result ==> FStar.Functions.in_image f (f x)) /\
;     (forall (any_result: (_: a -> Prims.GTot (FStar.Functions.image_of f))).
;         (fun x -> f x) == any_result ==>
;         FStar.Functions.is_bij any_result /\
;         (forall (pure_result: (_: FStar.Functions.image_of f -> Prims.GTot a)).
;             FStar.Functions.is_bij pure_result /\
;             FStar.Functions.is_inverse_of pure_result any_result /\
;             FStar.Functions.is_inverse_of any_result pure_result ==>
;             FStar.Functions.inverse_of_bij any_result == pure_result ==>
;             (forall (y: b).
;                 (* - Could not prove post-condition *)
;                 forall (any_result: b: Prims.bool{b <==> FStar.Functions.in_image f y})
;                   (k: Prims.pure_post a).
;                   (forall (x: a). {:pattern Prims.guard_free (k x)} k x) ==>
;                   any_result == true ==> FStar.Functions.in_image f y) /\
;             (forall (any_result: (_: b -> Prims.GTot a)).
;                 (fun y ->
;                     (match Prims.t2b (FStar.Functions.in_image f y) with
;                       | true -> pure_result y
;                       | _ -> def)
;                     <:
;                     a) ==
;                 any_result ==>
;                 (forall (any_result: (_: b -> Prims.GTot a)).
;                     any_result ==
;                     (fun y ->
;                         (match Prims.t2b (FStar.Functions.in_image f y) with
;                           | true -> FStar.Functions.inverse_of_bij (fun x -> f x) y
;                           | _ -> def)
;                         <:
;                         a) ==>
;                     (forall (return_val: (_: b -> Prims.GTot a)).
;                         return_val == any_result ==> p return_val)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inverse_of_inj’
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
       (HasType @x0 (Tm_type uu___96))
       (HasType @x1 (Tm_type uu___97))
       (HasType @x2 (Tm_refine_30c4ec85ad1b9bd89cd4b122afa3d99f uu___96 uu___97 @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType
           @x4
           (Prims.pure_post
            (U_max uu___96 uu___97)
            (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x0 uu___97 uu___96)))
          ;; def=FStar.Functions.fsti(54,20-54,28); use=FStar.Functions.fst(35,32-46,3)
          (Valid
           ;; def=FStar.Functions.fsti(54,20-54,28); use=FStar.Functions.fst(35,32-46,3)
           (FStar.Functions.is_inj uu___96 uu___97 @x0 @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Functions.fst(35,32-46,3)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or
               label_1
               (HasType
                @x5
                (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x0 uu___97 uu___96)))
              ;; def=FStar.Functions.fsti(55,28-55,37); use=FStar.Functions.fst(35,32-46,3)
              (or
               label_2
               ;; def=FStar.Functions.fsti(55,28-55,37); use=FStar.Functions.fst(35,32-46,3)
               (Valid
                ;; def=FStar.Functions.fsti(55,28-55,37); use=FStar.Functions.fst(35,32-46,3)
                (FStar.Functions.is_surj uu___97 uu___96 @x1 @x0 @x5)))
              ;; def=FStar.Functions.fsti(55,41-55,60); use=FStar.Functions.fst(35,32-46,3)
              (or
               label_3
               ;; def=FStar.Functions.fsti(55,41-55,60); use=FStar.Functions.fst(35,32-46,3)
               (Valid
                ;; def=FStar.Functions.fsti(55,41-55,60); use=FStar.Functions.fst(35,32-46,3)
                (FStar.Functions.is_inverse_of uu___96 uu___97 @x0 @x1 @x5 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(35,32-46,3)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(35,32-46,3)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(35,32-46,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(35,32-46,3)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Functions.fst(35,32-46,3)
         (and
          ;; def=FStar.Functions.fst(35,32-46,3); use=FStar.Functions.fst(35,32-46,3)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 @x0)
             ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(37,45-37,48)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 @x1)
                 ;; def=FStar.Functions.fst(37,21-37,48); use=FStar.Functions.fst(37,45-37,48)
                 (= (ApplyTT @x2 @x5) @x6))
                ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Functions.fst(37,45-37,48)
                (or
                 label_4
                 ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Functions.fst(37,45-37,48)
                 (Valid
                  ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Functions.fst(37,45-37,48)
                  (FStar.Functions.in_image uu___96 uu___97 @x0 @x1 @x2 (ApplyTT @x2 @x5)))))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(35,32-46,3)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType
               @x5
               (Tm_ghost_arrow_5597b98d098d7aa041ed06625a01af8b @x0 uu___96 uu___97 @x1 @x2))
              ;; def=FStar.Functions.fst(37,6-37,48); use=FStar.Functions.fst(37,6-37,48)
              (= (Tm_abs_248b3fde35111f1bb1dbcf3f9fea6423 @x0 uu___96 uu___97 @x1 @x2) @x5))
             ;; def=Prims.fst(409,29-409,97); use=FStar.Functions.fst(35,32-46,3)
             (and
              ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fst(35,32-46,3)
              (or
               label_5
               ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fst(35,32-46,3)
               (Valid
                ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fst(35,32-46,3)
                (FStar.Functions.is_bij
                 uu___96
                 uu___97
                 @x0
                 (FStar.Functions.image_of uu___96 uu___97 @x0 @x1 @x2)
                 @x5)))
              ;; def=Prims.fst(409,36-409,97); use=FStar.Functions.fst(35,32-46,3)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType
                   @x6
                   (Tm_ghost_arrow_514d532d656bc27557723d33cb51bc54 uu___96 uu___97 @x0 @x1 @x2))
                  ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Functions.fst(35,32-46,3)
                  (Valid
                   ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Functions.fst(35,32-46,3)
                   (FStar.Functions.is_bij
                    uu___97
                    uu___96
                    (FStar.Functions.image_of uu___96 uu___97 @x0 @x1 @x2)
                    @x0
                    @x6))
                  ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Functions.fst(35,32-46,3)
                  (Valid
                   ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Functions.fst(35,32-46,3)
                   (FStar.Functions.is_inverse_of
                    uu___96
                    uu___97
                    @x0
                    (FStar.Functions.image_of uu___96 uu___97 @x0 @x1 @x2)
                    @x6
                    @x5))
                  ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Functions.fst(35,32-46,3)
                  (Valid
                   ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Functions.fst(35,32-46,3)
                   (FStar.Functions.is_inverse_of
                    uu___97
                    uu___96
                    (FStar.Functions.image_of uu___96 uu___97 @x0 @x1 @x2)
                    @x0
                    @x5
                    @x6))
                  ;; def=FStar.Functions.fst(38,6-38,52); use=FStar.Functions.fst(38,6-38,52)
                  (=
                   (FStar.Functions.inverse_of_bij
                    uu___96
                    uu___97
                    @x0
                    (FStar.Functions.image_of uu___96 uu___97 @x0 @x1 @x2)
                    @x5)
                   @x6))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Functions.fst(35,32-46,3)
                 (and
                  ;; def=FStar.Functions.fst(35,32-46,3); use=FStar.Functions.fst(35,32-46,3)
                  (forall ((@x7 Term))
                   (! (implies
                     (HasType @x7 @x1)
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(42,6-44,14)
                     (forall ((@x8 Term))
                      (! (implies
                        (HasType
                         @x8
                         (Tm_refine_067f8b88109657e1abc828f384669706 uu___96 uu___97 @x0 @x1 @x2 @x7))
                        ;; def=FStar.Functions.fst(35,32-46,3); use=FStar.Functions.fst(35,32-46,3)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType @x9 (Prims.pure_post uu___96 @x0))
                            ;; def=Prims.fst(368,29-368,90); use=FStar.Functions.fst(42,6-44,14)
                            (forall ((@x10 Term))
                             (! ;; def=Prims.fst(368,86-368,89); use=FStar.Functions.fst(42,6-44,14)
                              (Valid
                               ;; def=Prims.fst(368,86-368,89); use=FStar.Functions.fst(42,6-44,14)
                               (ApplyTT @x9 @x10))
                              :pattern ((ApplyTT @x9 @x10))
                              :qid @query.10))
                            ;; def=FStar.Functions.fst(42,9-42,21); use=FStar.Functions.fst(42,9-42,21)
                            (= @x8 (BoxBool true)))
                           ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Functions.fst(43,21-43,22)
                           (or
                            label_6
                            ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Functions.fst(43,21-43,22)
                            (Valid
                             ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Functions.fst(43,21-43,22)
                             (FStar.Functions.in_image uu___96 uu___97 @x0 @x1 @x2 @x7))))
                          :qid @query.9)))
                       :qid @query.8)))
                    :qid @query.7))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(35,32-46,3)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType
                       @x7
                       (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x0 uu___97 uu___96))
                      ;; def=FStar.Functions.fst(40,6-44,14); use=FStar.Functions.fst(40,6-44,14)
                      (=
                       (Tm_abs_ac939ef6dbd57337a5a7e4e1a99feb67 @x1 @x0 uu___97 uu___96 @x6 @x3 @x2)
                       @x7))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(35,32-46,3)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType
                          @x8
                          (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x0 uu___97 uu___96))
                         ;; def=FStar.Functions.fst(35,20-46,3); use=FStar.Functions.fst(35,32-46,3)
                         (=
                          @x8
                          (Tm_abs_d381ac59c86a3f796c245a6adc296f6b @x1 @x0 uu___97 uu___96 @x2 @x3)))
                        ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType
                             @x9
                             (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd
                              @x1
                              @x0
                              uu___97
                              uu___96))
                            ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                            (= @x9 @x8))
                           ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                           (Valid
                            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                            (ApplyTT @x4 @x9)))
                          :qid @query.13)))
                       :qid @query.12)))
                    :qid @query.11))))
                :qid @query.6))))
            :qid @query.5))))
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

; QUERY ID: (FStar.Functions.inverse_of_inj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Fin.fin (Term) Term)
(declare-fun FStar.Fin.in_ (Universe Term Term) Term)
(declare-fun FStar.Fin.pigeonhole (Term Term) Term)
(declare-fun FStar.Fin.under (Term) Term)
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
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.init_ghost (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
; i: Prims.nat{i < len} -> Prims.GTot a
(declare-fun Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 (Term Term Universe) Term)
(declare-fun Tm_refine_03436d9988ec9077ee9c79c3f9445e38 (Term Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_a828023d3a7e4668dd6296b4c3d57fed (Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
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
; interpretation_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102
;;; Fact-ids: Name FStar.Seq.Base.init_aux_ghost; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(41,29-41,92); use=FStar.Seq.Base.fsti(41,75-41,102)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x1 @x2 @u3))
     ;; def=FStar.Seq.Base.fsti(41,29-41,92); use=FStar.Seq.Base.fsti(41,75-41,102)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x1))
        (HasType (ApplyTT @x0 @x4) @x2))
       :pattern ((ApplyTT @x0 @x4))
       :qid FStar.Seq.Base_interpretation_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x1 @x2 @u3)))
    :qid FStar.Seq.Base_interpretation_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102))
  :named FStar.Seq.Base_interpretation_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102))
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
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
; Equation for FStar.Fin.fin
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,4-40,7); use=FStar.Fin.fsti(40,4-40,7)
  (forall ((@x0 Term))
   (! (= (FStar.Fin.fin @x0) (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0))
    :pattern ((FStar.Fin.fin @x0))
    :qid equation_FStar.Fin.fin))
  :named equation_FStar.Fin.fin))
; Equation for FStar.Fin.in_
;;; Fact-ids: Name FStar.Fin.in_; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(58,4-58,7); use=FStar.Fin.fsti(58,4-58,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Fin.in_ @u0 @x1 @x2) (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
    :pattern ((FStar.Fin.in_ @u0 @x1 @x2))
    :qid equation_FStar.Fin.in_))
  :named equation_FStar.Fin.in_))
; Equation for FStar.Fin.under
;;; Fact-ids: Name FStar.Fin.under; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(46,4-46,9); use=FStar.Fin.fsti(46,4-46,9)
  (forall ((@x0 Term))
   (! (= (FStar.Fin.under @x0) (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
    :pattern ((FStar.Fin.under @x0))
    :qid equation_FStar.Fin.under))
  :named equation_FStar.Fin.under))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; haseq for Tm_refine_03436d9988ec9077ee9c79c3f9445e38
;;; Fact-ids: Name FStar.Fin.pigeonhole; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(73,11-73,26); use=FStar.Fin.fsti(73,11-73,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1)))
     (Valid
      (Prims.hasEq
       (U_max U_zero U_zero)
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1)
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1)))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1))))
    :qid haseqTm_refine_03436d9988ec9077ee9c79c3f9445e38))
  :named haseqTm_refine_03436d9988ec9077ee9c79c3f9445e38))
; haseq for Tm_refine_160fe7faad9a466b3cae8455bac5be60
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))))
    :qid haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_a828023d3a7e4668dd6296b4c3d57fed
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,19-40,43); use=FStar.Fin.fsti(40,19-40,43)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0))))
    :qid haseqTm_refine_a828023d3a7e4668dd6296b4c3d57fed))
  :named haseqTm_refine_a828023d3a7e4668dd6296b4c3d57fed))
; haseq for Tm_refine_c1424615841f28cac7fc34e92b7ff33c
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))))
    :qid haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
; kinding_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102
;;; Fact-ids: Name FStar.Seq.Base.init_aux_ghost; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(41,29-41,92); use=FStar.Seq.Base.fsti(41,75-41,102)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102))
  :named kinding_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102))
; Lemma: FStar.Seq.Base.hasEq_lemma
;;; Fact-ids: Name FStar.Seq.Base.hasEq_lemma; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
      (Valid
       ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
       (Prims.hasEq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
     (Valid
      ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
      (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1)))
    :qid lemma_FStar.Seq.Base.hasEq_lemma))
  :named lemma_FStar.Seq.Base.hasEq_lemma))
; Lemma: FStar.Seq.Base.init_ghost_index_
;;; Fact-ids: Name FStar.Seq.Base.init_ghost_index_; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x2 @x1 @u0))
      (HasType @x4 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(227,20-227,27); use=FStar.Seq.Base.fsti(227,20-227,27)
      (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x2)))
     ;; def=FStar.Seq.Base.fsti(228,13-228,62); use=FStar.Seq.Base.fsti(228,13-228,62)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.init_ghost @u0 @x1 @x2 @x3) @x4)
      (ApplyTT @x3 @x4)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.init_ghost @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.init_ghost_index_))
  :named lemma_FStar.Seq.Base.init_ghost_index_))
; Lemma: FStar.Seq.Base.lemma_init_ghost_len
;;; Fact-ids: Name FStar.Seq.Base.lemma_init_ghost_len; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x2 @x1 @u0)))
     ;; def=FStar.Seq.Base.fsti(109,11-109,47); use=FStar.Seq.Base.fsti(109,11-109,47)
     (= (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.init_ghost @u0 @x1 @x2 @x3)) @x2))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.init_ghost @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_init_ghost_len))
  :named lemma_FStar.Seq.Base.lemma_init_ghost_len))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name FStar.Fin.pigeonhole; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(73,11-73,26); use=FStar.Fin.fsti(73,11-73,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3)
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3)))
      (let ((@lb4 @x1))
       ;; def=FStar.Fin.fsti(75,32-75,70); use=FStar.Fin.fsti(75,32-75,70)
       (and
        ;; def=FStar.Fin.fsti(75,32-75,39); use=FStar.Fin.fsti(75,32-75,39)
        (<
         (BoxInt_proj_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
         (BoxInt_proj_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
        ;; def=FStar.Fin.fsti(75,43-75,70); use=FStar.Fin.fsti(75,43-75,70)
        (=
         (FStar.Seq.Base.index
          U_zero
          (FStar.Fin.under @x2)
          @x3
          (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
         (FStar.Seq.Base.index
          U_zero
          (FStar.Fin.under @x2)
          @x3
          (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_03436d9988ec9077ee9c79c3f9445e38))
  :named refinement_interpretation_Tm_refine_03436d9988ec9077ee9c79c3f9445e38))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Base.fsti(32,40-32,52)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,19-40,43); use=FStar.Fin.fsti(40,19-40,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Fin.fsti(40,27-40,33)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x1))
      ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Fin.fsti(40,37-40,42)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x2)))
    :qid refinement_interpretation_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
  :named refinement_interpretation_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(36,48-36,55); use=FStar.Seq.Base.fsti(36,48-36,55)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
    :qid refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; refinement kinding
;;; Fact-ids: Name FStar.Fin.pigeonhole; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(73,11-73,26); use=FStar.Fin.fsti(73,11-73,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1) (Tm_type (U_max U_zero U_zero)))
    :pattern
     ((HasType (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1) (Tm_type (U_max U_zero U_zero))))
    :qid refinement_kinding_Tm_refine_03436d9988ec9077ee9c79c3f9445e38))
  :named refinement_kinding_Tm_refine_03436d9988ec9077ee9c79c3f9445e38))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,19-40,43); use=FStar.Fin.fsti(40,19-40,43)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
  :named refinement_kinding_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,4-40,7); use=FStar.Fin.fsti(40,4-40,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (FStar.Fin.fin @x0) (Tm_type U_zero)))
    :pattern ((FStar.Fin.fin @x0))
    :qid typing_FStar.Fin.fin))
  :named typing_FStar.Fin.fin))
; free var typing
;;; Fact-ids: Name FStar.Fin.in_; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(58,4-58,7); use=FStar.Fin.fsti(58,4-58,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Fin.in_ @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((FStar.Fin.in_ @u0 @x1 @x2))
    :qid typing_FStar.Fin.in_))
  :named typing_FStar.Fin.in_))
; free var typing
;;; Fact-ids: Name FStar.Fin.pigeonhole; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(72,4-72,14); use=FStar.Fin.fsti(72,4-72,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Fin.fsti(74,16-74,30); use=FStar.Fin.fsti(74,16-74,30)
      (>
       (BoxInt_proj_0 (FStar.Seq.Base.length U_zero (FStar.Fin.under @x0) @x1))
       (BoxInt_proj_0 @x0))
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.Seq.Base.seq U_zero (FStar.Fin.under @x0))))
     (HasType (FStar.Fin.pigeonhole @x0 @x1) (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1)))
    :pattern ((FStar.Fin.pigeonhole @x0 @x1))
    :qid typing_FStar.Fin.pigeonhole))
  :named typing_FStar.Fin.pigeonhole))
; free var typing
;;; Fact-ids: Name FStar.Fin.under; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(46,4-46,9); use=FStar.Fin.fsti(46,4-46,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (FStar.Fin.under @x0) (Tm_type U_zero)))
    :pattern ((FStar.Fin.under @x0))
    :qid typing_FStar.Fin.under))
  :named typing_FStar.Fin.under))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,4-32,9); use=FStar.Seq.Base.fsti(32,4-32,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (HasType (FStar.Seq.Base.index @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Seq.Base.index @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.index))
  :named typing_FStar.Seq.Base.index))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.init_ghost; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,26-44,36); use=FStar.Seq.Base.fsti(44,26-44,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x2 @x1 @u0)))
     (HasType (FStar.Seq.Base.init_ghost @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.init_ghost @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.init_ghost))
  :named typing_FStar.Seq.Base.init_ghost))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.length; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(26,4-26,10); use=FStar.Seq.Base.fsti(26,4-26,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.Seq.Base.length @u0 @x1 @x2))
    :qid typing_FStar.Seq.Base.length))
  :named typing_FStar.Seq.Base.length))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Seq.Base.seq @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid typing_FStar.Seq.Base.seq))
  :named typing_FStar.Seq.Base.seq))
; free var typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; _: fin n1 -> Prims.GTot (fin n2)
(declare-fun Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 (Term Term) Term)
; kinding_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(48,43-48,66); use=FStar.Functions.fst(48,43-48,66)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9))
  :named kinding_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(48,43-48,66); use=FStar.Functions.fst(48,43-48,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x2 @x3)))
    :qid FStar.Functions_pre_typing_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9))
  :named FStar.Functions_pre_typing_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9))
; interpretation_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Functions.fst(48,43-48,66); use=FStar.Functions.fst(48,43-48,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x1 @x2))
     ;; def=FStar.Functions.fst(48,43-48,66); use=FStar.Functions.fst(48,43-48,66)
     (forall ((@x3 Term))
      (! (implies (HasType @x3 (FStar.Fin.fin @x1)) (HasType (ApplyTT @x0 @x3) (FStar.Fin.fin @x2)))
       :pattern ((ApplyTT @x0 @x3))
       :qid FStar.Functions_interpretation_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x1 @x2)))
    :qid FStar.Functions_interpretation_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9))
  :named FStar.Functions_interpretation_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9))

; Encoding query formula : forall (n1: Prims.nat)
;   (n2: Prims.nat{n2 < n1})
;   (f: (_: FStar.Fin.fin n1 -> Prims.GTot (FStar.Fin.fin n2))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). ~(FStar.Functions.is_inj f) ==> p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (n2 = 0 == true ==>
;           0 < n1 /\
;           (forall (any_result: Prims.int).
;               0 == any_result ==>
;               (forall (any_result: FStar.Fin.fin n2).
;                   f 0 == any_result ==> (forall (any_result: Prims.unit). k any_result)))) /\
;         (~(n2 = 0 = true) ==>
;           (forall (b: Prims.bool).
;               n2 = 0 == b ==>
;               (forall (i: Prims.int). i >= 0 /\ i < n1 ==> 0 <= i /\ i < n1) /\
;               (forall (_: FStar.Fin.fin n1) (k: Prims.int). 0 <= k /\ k < n2 ==> k >= 0 /\ k < n2) /\
;               (forall (any_result: (_: FStar.Fin.fin n1 -> Prims.GTot (FStar.Fin.fin n2))).
;                   f == any_result ==>
;                   (forall (any_result: FStar.Seq.Base.seq (FStar.Fin.under n2)).
;                       FStar.Seq.Base.init_ghost n1 f == any_result ==>
;                       FStar.Seq.Base.length any_result > n2 /\
;                       (forall (pure_result: FStar.Fin.in_ any_result & FStar.Fin.in_ any_result).
;                           (let i1, i2 = pure_result in
;                             i1 < i2 /\
;                             FStar.Seq.Base.index any_result i1 = FStar.Seq.Base.index any_result i2) ==>
;                           FStar.Fin.pigeonhole any_result == pure_result ==>
;                           (forall (b: FStar.Fin.in_ any_result) (b: FStar.Fin.in_ any_result).
;                               pure_result == (b, b) ==>
;                               (forall (any_result: Prims.unit). k any_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pigeon’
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
       (HasType @x0 Prims.nat)
       (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
       (HasType @x2 (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Functions.fst(50,2-56,3)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Functions.fst(49,8-49,22); use=FStar.Functions.fst(50,2-56,3)
              (or
               label_2
               ;; def=FStar.Functions.fst(49,8-49,22); use=FStar.Functions.fst(50,2-56,3)
               (not
                ;; def=FStar.Functions.fst(49,11-49,21); use=FStar.Functions.fst(50,2-56,3)
                (Valid
                 ;; def=FStar.Functions.fst(49,11-49,21); use=FStar.Functions.fst(50,2-56,3)
                 (FStar.Functions.is_inj U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1) @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(50,2-56,3)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(50,2-56,3)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(50,2-56,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Functions.fst(50,2-56,3)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.Functions.fst(50,2-56,3)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(368,4-368,99); use=FStar.Functions.fst(50,2-56,3)
             (forall ((@x5 Term))
              (! (implies
                ;; def=Prims.fst(368,75-368,81); use=FStar.Functions.fst(50,2-56,3)
                (Valid
                 ;; def=Prims.fst(368,75-368,81); use=FStar.Functions.fst(50,2-56,3)
                 (ApplyTT @x3 @x5))
                ;; def=Prims.fst(368,86-368,89); use=FStar.Functions.fst(50,2-56,3)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.Functions.fst(50,2-56,3)
                 (ApplyTT @x4 @x5)))
               :weight 0
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.Functions.fst(50,2-56,3)
            (and
             (implies
              ;; def=FStar.Functions.fst(50,5-50,11); use=FStar.Functions.fst(50,5-50,11)
              (= (Prims.op_Equality Prims.int @x1 (BoxInt 0)) (BoxBool true))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Functions.fst(50,2-56,3)
              (and
               ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Functions.fst(51,17-51,18)
               (or
                label_3
                ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Functions.fst(51,17-51,18)
                (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x0)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(50,2-56,3)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.int)
                   ;; def=FStar.Functions.fst(50,2-56,3); use=FStar.Functions.fst(50,2-56,3)
                   (= (BoxInt 0) @x5))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(50,2-56,3)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (FStar.Fin.fin @x1))
                      ;; def=FStar.Functions.fst(51,11-51,18); use=FStar.Functions.fst(51,11-51,18)
                      (= (ApplyTT @x2 (BoxInt 0)) @x6))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(50,2-56,3)
                     (forall ((@x7 Term))
                      (! (implies
                        (HasType @x7 Prims.unit)
                        ;; def=Prims.fst(419,90-419,102); use=FStar.Functions.fst(50,2-56,3)
                        (Valid
                         ;; def=Prims.fst(419,90-419,102); use=FStar.Functions.fst(50,2-56,3)
                         (ApplyTT @x4 @x7)))
                       :qid @query.7)))
                    :qid @query.6)))
                 :qid @query.5))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.Functions.fst(50,2-56,3)
              (not
               ;; def=FStar.Functions.fst(50,5-50,11); use=FStar.Functions.fst(50,5-50,11)
               (= (Prims.op_Equality Prims.int @x1 (BoxInt 0)) (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.Functions.fst(50,2-56,3)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.bool)
                  ;; def=FStar.Functions.fst(50,5-56,3); use=FStar.Functions.fst(50,5-56,3)
                  (= (Prims.op_Equality Prims.int @x1 (BoxInt 0)) @x5))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Functions.fst(50,2-56,3)
                 (and
                  ;; def=FStar.Functions.fst(53,50-53,51); use=FStar.Functions.fst(53,50-53,51)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.int)
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Functions.fst(53,50-53,51)
                      (>= (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))
                      ;; def=FStar.Seq.Base.fsti(44,79-44,86); use=FStar.Functions.fst(53,50-53,51)
                      (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 @x0)))
                     ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Functions.fst(53,50-53,51)
                     (and
                      ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Functions.fst(53,50-53,51)
                      (or
                       label_4
                       ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Functions.fst(53,50-53,51)
                       (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x6)))
                      ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Functions.fst(53,50-53,51)
                      (or
                       label_5
                       ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Functions.fst(53,50-53,51)
                       (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 @x0)))))
                    :qid @query.9))
                  ;; def=FStar.Functions.fst(53,50-53,51); use=FStar.Functions.fst(53,50-53,51)
                  (forall ((@x6 Term) (@x7 Term))
                   (! (implies
                     (and
                      (HasType @x6 (FStar.Fin.fin @x0))
                      (HasType @x7 Prims.int)
                      ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Functions.fst(53,50-53,51)
                      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x7))
                      ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Functions.fst(53,50-53,51)
                      (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 @x1)))
                     ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Functions.fst(53,50-53,51)
                     (and
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Functions.fst(53,50-53,51)
                      (or
                       label_6
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Functions.fst(53,50-53,51)
                       (>= (BoxInt_proj_0 @x7) (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Functions.fst(53,50-53,51)
                      (or
                       label_7
                       ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Functions.fst(53,50-53,51)
                       (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 @x1)))))
                    :qid @query.10))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(50,2-56,3)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x0 @x1))
                      ;; def=FStar.Seq.Base.fsti(44,60-44,68); use=FStar.Functions.fst(50,2-56,3)
                      (= @x2 @x6))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(50,2-56,3)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (FStar.Seq.Base.seq U_zero (FStar.Fin.under @x1)))
                         ;; def=FStar.Functions.fst(53,8-53,51); use=FStar.Functions.fst(53,8-53,51)
                         (= (FStar.Seq.Base.init_ghost U_zero (FStar.Fin.under @x1) @x0 @x2) @x7))
                        ;; def=Prims.fst(409,29-409,97); use=FStar.Functions.fst(54,19-54,29)
                        (and
                         ;; def=FStar.Fin.fsti(74,16-74,30); use=FStar.Functions.fst(54,19-54,29)
                         (or
                          label_8
                          ;; def=FStar.Fin.fsti(74,16-74,30); use=FStar.Functions.fst(54,19-54,29)
                          (>
                           (BoxInt_proj_0 (FStar.Seq.Base.length U_zero (FStar.Fin.under @x1) @x7))
                           (BoxInt_proj_0 @x1)))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.Functions.fst(54,19-54,29)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType
                              @x8
                              (FStar.Pervasives.Native.tuple2
                               U_zero
                               U_zero
                               (FStar.Fin.in_ U_zero (FStar.Fin.under @x1) @x7)
                               (FStar.Fin.in_ U_zero (FStar.Fin.under @x1) @x7)))
                             (let ((@lb9 @x8))
                              ;; def=FStar.Fin.fsti(75,32-75,70); use=FStar.Functions.fst(54,19-54,29)
                              (and
                               ;; def=FStar.Fin.fsti(75,32-75,39); use=FStar.Functions.fst(54,19-54,29)
                               (<
                                (BoxInt_proj_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb9))
                                (BoxInt_proj_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb9)))
                               ;; def=FStar.Fin.fsti(75,43-75,70); use=FStar.Functions.fst(54,19-54,29)
                               (=
                                (FStar.Seq.Base.index
                                 U_zero
                                 (FStar.Fin.under @x1)
                                 @x7
                                 (FStar.Pervasives.Native.Mktuple2_@_1 @lb9))
                                (FStar.Seq.Base.index
                                 U_zero
                                 (FStar.Fin.under @x1)
                                 @x7
                                 (FStar.Pervasives.Native.Mktuple2_@_2 @lb9)))))
                             ;; def=FStar.Functions.fst(54,8-54,35); use=FStar.Functions.fst(54,8-54,35)
                             (= (FStar.Fin.pigeonhole @x1 @x7) @x8))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.Functions.fst(50,2-56,3)
                            (forall ((@x9 Term))
                             (! (implies
                               (HasType @x9 (FStar.Fin.in_ U_zero (FStar.Fin.under @x1) @x7))
                               ;; def=Prims.fst(381,28-381,49); use=FStar.Functions.fst(50,2-56,3)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 (FStar.Fin.in_ U_zero (FStar.Fin.under @x1) @x7))
                                   ;; def=FStar.Functions.fst(54,8-54,12); use=FStar.Functions.fst(54,8-54,12)
                                   (=
                                    @x8
                                    (FStar.Pervasives.Native.Mktuple2
                                     U_zero
                                     U_zero
                                     (FStar.Fin.in_ U_zero (FStar.Fin.under @x1) @x7)
                                     (FStar.Fin.in_ U_zero (FStar.Fin.under @x1) @x7)
                                     @x9
                                     @x10)))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Functions.fst(50,2-56,3)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (HasType @x11 Prims.unit)
                                     ;; def=Prims.fst(419,90-419,102); use=FStar.Functions.fst(50,2-56,3)
                                     (Valid
                                      ;; def=Prims.fst(419,90-419,102); use=FStar.Functions.fst(50,2-56,3)
                                      (ApplyTT @x4 @x11)))
                                    :qid @query.16)))
                                 :qid @query.15)))
                              :qid @query.14)))
                           :qid @query.13))))
                       :qid @query.12)))
                    :qid @query.11))))
                :qid @query.8)))))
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

; QUERY ID: (FStar.Functions.pigeon, 1)
; STATUS: unsat
