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

(declare-fun FStar.Functions.inverse_of_bij (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.is_bij (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.is_inj (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.is_inverse_of (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.Functions.is_surj (Universe Universe Term Term Term) Term)
(declare-fun FStar.Math.Exp.exp0 (Term) Term)
(declare-fun FStar.Math.Exp.exp0@tok () Term)
(declare-fun FStar.Math.Exp.rpos () Term)
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 (Term Universe Universe Term Term) Term)
(declare-fun Tm_abs_595f139d091b49f00427621a6c2c3958 (Term Universe Universe Term Term) Term)
(declare-fun Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_d74eb59ccc664597813572c870b6c41a (Term Universe Term Term) Term)
; _: real -> rpos
(declare-fun Tm_arrow_7894c0483d4cd03c8cda078f1b41e435 () Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a -> Prims.GTot b
(declare-fun Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd (Term Term Universe Universe) Term)
(declare-fun Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
; interpretation_Tm_arrow_7894c0483d4cd03c8cda078f1b41e435
;;; Fact-ids: Name FStar.Math.Exp.exp0; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(9,18-9,30); use=FStar.Math.Exp.fst(9,18-9,30)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_7894c0483d4cd03c8cda078f1b41e435)
     (and
      ;; def=FStar.Math.Exp.fst(9,18-9,30); use=FStar.Math.Exp.fst(9,18-9,30)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 FStar.Real.real) (HasType (ApplyTT @x0 @x1) FStar.Math.Exp.rpos))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Math.Exp_interpretation_Tm_arrow_7894c0483d4cd03c8cda078f1b41e435.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_7894c0483d4cd03c8cda078f1b41e435))
    :qid FStar.Math.Exp_interpretation_Tm_arrow_7894c0483d4cd03c8cda078f1b41e435))
  :named FStar.Math.Exp_interpretation_Tm_arrow_7894c0483d4cd03c8cda078f1b41e435))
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
; Equation for FStar.Math.Exp.rpos
;;; Fact-ids: Name FStar.Math.Exp.rpos; Namespace FStar.Math.Exp
(assert
 (! (= FStar.Math.Exp.rpos Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_FStar.Math.Exp.rpos))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; function token typing
;;; Fact-ids: Name FStar.Math.Exp.exp0; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(9,11-9,15); use=FStar.Math.Exp.fst(9,11-9,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.Math.Exp.exp0@tok Tm_arrow_7894c0483d4cd03c8cda078f1b41e435))
     ;; def=FStar.Math.Exp.fst(9,11-9,15); use=FStar.Math.Exp.fst(9,11-9,15)
     (forall ((@x1 Term))
      (! (= (ApplyTT FStar.Math.Exp.exp0@tok @x1) (FStar.Math.Exp.exp0 @x1))
       :pattern ((FStar.Math.Exp.exp0 @x1))
       :qid function_token_typing_FStar.Math.Exp.exp0.1)))
    :pattern ((ApplyTT @x0 FStar.Math.Exp.exp0@tok))
    :qid function_token_typing_FStar.Math.Exp.exp0))
  :named function_token_typing_FStar.Math.Exp.exp0))
; function token typing
;;; Fact-ids: Name FStar.Math.Exp.rpos; Namespace FStar.Math.Exp
(assert
 (! (HasType FStar.Math.Exp.rpos (Tm_type U_zero)) :named function_token_typing_FStar.Math.Exp.rpos))
; function token typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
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
; haseq for Tm_refine_588475a4f32aab63f8300c00cddd4868
;;; Fact-ids: Name FStar.Math.Exp.rpos; Namespace FStar.Math.Exp
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_588475a4f32aab63f8300c00cddd4868))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_588475a4f32aab63f8300c00cddd4868))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; kinding_Tm_arrow_7894c0483d4cd03c8cda078f1b41e435
;;; Fact-ids: Name FStar.Math.Exp.exp0; Namespace FStar.Math.Exp
(assert
 (! (HasType Tm_arrow_7894c0483d4cd03c8cda078f1b41e435 (Tm_type U_zero))
  :named kinding_Tm_arrow_7894c0483d4cd03c8cda078f1b41e435))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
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
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
; real inversion
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.Real.real) (is-BoxReal @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Real.real))
    :qid real_inversion))
  :named real_inversion))
; real typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Real))
   (! (HasType (BoxReal @u0) FStar.Real.real) :pattern ((BoxReal @u0)) :qid real_typing))
  :named real_typing))
; refinement_interpretation
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(46,11-46,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x4 @x5 @u2 @u3))
      ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Functions.fsti(48,28-48,36)
      (Valid
       ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Functions.fsti(48,28-48,36)
       (FStar.Functions.is_bij @u2 @u3 @x4 @x5 @x1))
      ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Functions.fsti(48,40-48,59)
      (Valid
       ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Functions.fsti(48,40-48,59)
       (FStar.Functions.is_inverse_of @u3 @u2 @x5 @x4 @x1 @x6))
      ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Functions.fsti(48,63-48,82)
      (Valid
       ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Functions.fsti(48,63-48,82)
       (FStar.Functions.is_inverse_of @u2 @u3 @x4 @x5 @x6 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_0752e98a8041d3bde6eb1d7475f31a97))
  :named refinement_interpretation_Tm_refine_0752e98a8041d3bde6eb1d7475f31a97))
; refinement_interpretation
;;; Fact-ids: Name FStar.Math.Exp.rpos; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(6,12-6,29); use=FStar.Math.Exp.fst(6,12-6,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868)
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=FStar.Math.Exp.fst(6,19-6,28); use=FStar.Math.Exp.fst(6,19-6,28)
      (Valid
       ;; def=FStar.Math.Exp.fst(6,19-6,28); use=FStar.Math.Exp.fst(6,19-6,28)
       (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868))
    :qid refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
  :named refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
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
;;; Fact-ids: Name FStar.Math.Exp.rpos; Namespace FStar.Math.Exp
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; Name-token correspondence
;;; Fact-ids: Name FStar.Math.Exp.exp0; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(9,11-9,15); use=FStar.Math.Exp.fst(9,11-9,15)
  (forall ((@x0 Term))
   (! (= (ApplyTT FStar.Math.Exp.exp0@tok @x0) (FStar.Math.Exp.exp0 @x0))
    :pattern ((ApplyTT FStar.Math.Exp.exp0@tok @x0))
    :qid token_correspondence_FStar.Math.Exp.exp0))
  :named token_correspondence_FStar.Math.Exp.exp0))
; free var typing
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,4-45,18); use=FStar.Functions.fsti(45,4-45,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fsti(47,20-47,28)
      (Valid
       ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fsti(47,20-47,28)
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
;;; Fact-ids: Name FStar.Math.Exp.exp0; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(9,11-9,15); use=FStar.Math.Exp.fst(9,11-9,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Real.real) (HasType (FStar.Math.Exp.exp0 @x0) FStar.Math.Exp.rpos))
    :pattern ((FStar.Math.Exp.exp0 @x0))
    :qid typing_FStar.Math.Exp.exp0))
  :named typing_FStar.Math.Exp.exp0))
; free var typing
;;; Fact-ids: Name FStar.Math.Exp.rpos; Namespace FStar.Math.Exp
(assert
 (! (HasType FStar.Math.Exp.rpos (Tm_type U_zero)) :named typing_FStar.Math.Exp.rpos))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Greater_Dot @x0 @x1) Prims.prop))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Greater_Dot))
  :named typing_FStar.Real.op_Greater_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named typing_FStar.Real.real))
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.Math.Exp.exp0@tok))
  :named @kick_partial_app_7e8eb3ec3788dee31d051bfb1f4f978f))
; _: rpos -> Prims.GTot real
(declare-fun Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6 () Term)
; kinding_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6 (Tm_type U_zero))
  :named kinding_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Exp.fst(27,34-27,44); use=Prims.fst(407,7-407,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6))
    :qid FStar.Math.Exp_pre_typing_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6))
  :named FStar.Math.Exp_pre_typing_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6))
; interpretation_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Exp.fst(27,34-27,44); use=Prims.fst(407,7-407,11)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6)
     (and
      ;; def=FStar.Math.Exp.fst(27,34-27,44); use=Prims.fst(407,7-407,11)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 FStar.Math.Exp.rpos) (HasType (ApplyTT @x0 @x1) FStar.Real.real))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Math.Exp_interpretation_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6))
    :qid FStar.Math.Exp_interpretation_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6))
  :named FStar.Math.Exp_interpretation_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6))








; Encoding query formula : forall (pure_result: Prims.unit).
;   (forall (x: FStar.Real.real) (y: FStar.Real.real).
;       FStar.Math.Exp.exp0 x == FStar.Math.Exp.exp0 y ==> x == y) ==>
;   (forall (pure_result: Prims.unit).
;       (forall (x: FStar.Math.Exp.rpos). exists (y: FStar.Real.real). FStar.Math.Exp.exp0 y == x) ==>
;       FStar.Functions.is_bij FStar.Math.Exp.exp0 /\
;       (forall (pure_result: (_: FStar.Math.Exp.rpos -> Prims.GTot FStar.Real.real)).
;           FStar.Functions.is_bij pure_result /\
;           FStar.Functions.is_inverse_of pure_result FStar.Math.Exp.exp0 /\
;           FStar.Functions.is_inverse_of FStar.Math.Exp.exp0 pure_result ==>
;           FStar.Functions.inverse_of_bij FStar.Math.Exp.exp0 == pure_result ==>
;           FStar.Functions.is_bij (FStar.Functions.inverse_of_bij FStar.Math.Exp.exp0) /\
;           FStar.Functions.is_inverse_of (FStar.Functions.inverse_of_bij FStar.Math.Exp.exp0)
;             FStar.Math.Exp.exp0 /\
;           FStar.Functions.is_inverse_of FStar.Math.Exp.exp0
;             (FStar.Functions.inverse_of_bij FStar.Math.Exp.exp0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let log0’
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
   ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(25,12-25,26)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Prims.unit)
       ;; def=FStar.Classical.fsti(233,12-233,43); use=FStar.Math.Exp.fst(25,12-25,26)
       (forall ((@x1 Term) (@x2 Term))
        (! (implies
          (and
           (HasType @x1 FStar.Real.real)
           (HasType @x2 FStar.Real.real)
           ;; def=FStar.Math.Exp.fst(17,19-17,35); use=FStar.Math.Exp.fst(25,12-25,26)
           (= (FStar.Math.Exp.exp0 @x1) (FStar.Math.Exp.exp0 @x2)))
          ;; def=FStar.Math.Exp.fst(17,40-17,46); use=FStar.Math.Exp.fst(25,12-25,26)
          (= @x1 @x2))
         :qid @query.1)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(26,12-26,24)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.unit)
          ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Math.Exp.fst(26,12-26,24)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 FStar.Math.Exp.rpos)
             ;; def=FStar.Math.Exp.fst(21,19-21,47); use=FStar.Math.Exp.fst(26,12-26,24)
             (exists ((@x3 Term))
              (! (and
                (HasType @x3 FStar.Real.real)
                ;; def=FStar.Math.Exp.fst(21,36-21,47); use=FStar.Math.Exp.fst(26,12-26,24)
                (= (FStar.Math.Exp.exp0 @x3) @x2))
               :qid @query.4)))
            :qid @query.3)))
         ;; def=Prims.fst(409,29-409,97); use=Prims.fst(407,7-407,11)
         (and
          ;; def=FStar.Functions.fsti(47,20-47,28); use=Prims.fst(407,7-407,11)
          (or
           label_1
           ;; def=FStar.Functions.fsti(47,20-47,28); use=Prims.fst(407,7-407,11)
           (Valid
            ;; def=FStar.Functions.fsti(47,20-47,28); use=Prims.fst(407,7-407,11)
            (FStar.Functions.is_bij
             U_zero
             U_zero
             FStar.Real.real
             FStar.Math.Exp.rpos
             FStar.Math.Exp.exp0@tok)))
          ;; def=Prims.fst(409,36-409,97); use=Prims.fst(407,7-407,11)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6)
              ;; def=FStar.Functions.fsti(48,28-48,36); use=Prims.fst(407,7-407,11)
              (Valid
               ;; def=FStar.Functions.fsti(48,28-48,36); use=Prims.fst(407,7-407,11)
               (FStar.Functions.is_bij U_zero U_zero FStar.Math.Exp.rpos FStar.Real.real @x2))
              ;; def=FStar.Functions.fsti(48,40-48,59); use=Prims.fst(407,7-407,11)
              (Valid
               ;; def=FStar.Functions.fsti(48,40-48,59); use=Prims.fst(407,7-407,11)
               (FStar.Functions.is_inverse_of
                U_zero
                U_zero
                FStar.Real.real
                FStar.Math.Exp.rpos
                @x2
                FStar.Math.Exp.exp0@tok))
              ;; def=FStar.Functions.fsti(48,63-48,82); use=Prims.fst(407,7-407,11)
              (Valid
               ;; def=FStar.Functions.fsti(48,63-48,82); use=Prims.fst(407,7-407,11)
               (FStar.Functions.is_inverse_of
                U_zero
                U_zero
                FStar.Math.Exp.rpos
                FStar.Real.real
                FStar.Math.Exp.exp0@tok
                @x2))
              ;; def=FStar.Math.Exp.fst(24,11-27,49); use=FStar.Math.Exp.fst(24,11-27,49)
              (=
               (FStar.Functions.inverse_of_bij
                U_zero
                U_zero
                FStar.Real.real
                FStar.Math.Exp.rpos
                FStar.Math.Exp.exp0@tok)
               @x2))
             ;; def=FStar.Math.Exp.fst(24,35-24,95); use=FStar.Math.Exp.fst(27,2-27,49)
             (and
              ;; def=FStar.Math.Exp.fst(24,35-24,43); use=FStar.Math.Exp.fst(27,2-27,49)
              (or
               label_2
               ;; def=FStar.Math.Exp.fst(24,35-24,43); use=FStar.Math.Exp.fst(27,2-27,49)
               (Valid
                ;; def=FStar.Math.Exp.fst(24,35-24,43); use=FStar.Math.Exp.fst(27,2-27,49)
                (FStar.Functions.is_bij
                 U_zero
                 U_zero
                 FStar.Math.Exp.rpos
                 FStar.Real.real
                 (FStar.Functions.inverse_of_bij
                  U_zero
                  U_zero
                  FStar.Real.real
                  FStar.Math.Exp.rpos
                  FStar.Math.Exp.exp0@tok))))
              ;; def=FStar.Math.Exp.fst(24,47-24,69); use=FStar.Math.Exp.fst(27,2-27,49)
              (or
               label_3
               ;; def=FStar.Math.Exp.fst(24,47-24,69); use=FStar.Math.Exp.fst(27,2-27,49)
               (Valid
                ;; def=FStar.Math.Exp.fst(24,47-24,69); use=FStar.Math.Exp.fst(27,2-27,49)
                (FStar.Functions.is_inverse_of
                 U_zero
                 U_zero
                 FStar.Real.real
                 FStar.Math.Exp.rpos
                 (FStar.Functions.inverse_of_bij
                  U_zero
                  U_zero
                  FStar.Real.real
                  FStar.Math.Exp.rpos
                  FStar.Math.Exp.exp0@tok)
                 FStar.Math.Exp.exp0@tok)))
              ;; def=FStar.Math.Exp.fst(24,73-24,95); use=FStar.Math.Exp.fst(27,2-27,49)
              (or
               label_4
               ;; def=FStar.Math.Exp.fst(24,73-24,95); use=FStar.Math.Exp.fst(27,2-27,49)
               (Valid
                ;; def=FStar.Math.Exp.fst(24,73-24,95); use=FStar.Math.Exp.fst(27,2-27,49)
                (FStar.Functions.is_inverse_of
                 U_zero
                 U_zero
                 FStar.Math.Exp.rpos
                 FStar.Real.real
                 FStar.Math.Exp.exp0@tok
                 (FStar.Functions.inverse_of_bij
                  U_zero
                  U_zero
                  FStar.Real.real
                  FStar.Math.Exp.rpos
                  FStar.Math.Exp.exp0@tok))))))
            :qid @query.5))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Math.Exp.log0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Math.Exp.exp (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Math.Exp.log0; Namespace FStar.Math.Exp
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.Math.Exp.exp0@tok))
  :named @kick_partial_app_7e8eb3ec3788dee31d051bfb1f4f978f))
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
; Equation for FStar.Math.Exp.exp
;;; Fact-ids: Name FStar.Math.Exp.exp; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(14,4-14,7); use=FStar.Math.Exp.fst(14,4-14,7)
  (forall ((@x0 Term))
   (! (= (FStar.Math.Exp.exp @x0) (FStar.Math.Exp.exp0 @x0))
    :pattern ((FStar.Math.Exp.exp @x0))
    :qid equation_FStar.Math.Exp.exp))
  :named equation_FStar.Math.Exp.exp))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
;;; Fact-ids: Name FStar.Math.Exp.exp; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(14,4-14,7); use=FStar.Math.Exp.fst(14,4-14,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Real.real) (HasType (FStar.Math.Exp.exp @x0) FStar.Real.real))
    :pattern ((FStar.Math.Exp.exp @x0))
    :qid typing_FStar.Math.Exp.exp))
  :named typing_FStar.Math.Exp.exp))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Real.real).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.Math.Exp.exp x >. 0.0R ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let exp_positive’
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
      (HasType @x0 FStar.Real.real)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(34,4-34,6)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Math.Exp.fst(32,19-32,32); use=FStar.Math.Exp.fst(34,4-34,6)
              (or
               label_2
               ;; def=FStar.Math.Exp.fst(32,19-32,32); use=FStar.Math.Exp.fst(34,4-34,6)
               (Valid
                ;; def=FStar.Math.Exp.fst(32,19-32,32); use=FStar.Math.Exp.fst(34,4-34,6)
                (FStar.Real.op_Greater_Dot (FStar.Math.Exp.exp @x0) (BoxReal 0.0)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(34,4-34,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(34,4-34,6)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(34,4-34,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(34,4-34,6)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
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

; QUERY ID: (FStar.Math.Exp.exp_positive, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Math.Exp.exp_positive
;;; Fact-ids: Name FStar.Math.Exp.exp_positive; Namespace FStar.Math.Exp
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Real.real)
     ;; def=FStar.Math.Exp.fsti(14,19-14,32); use=FStar.Math.Exp.fst(31,4-31,16)
     (Valid
      ;; def=FStar.Math.Exp.fsti(14,19-14,32); use=FStar.Math.Exp.fst(31,4-31,16)
      (FStar.Real.op_Greater_Dot (FStar.Math.Exp.exp @x0) (BoxReal 0.0))))
    :pattern ((FStar.Math.Exp.exp @x0))
    :qid lemma_FStar.Math.Exp.exp_positive))
  :named lemma_FStar.Math.Exp.exp_positive))
(push) ;; push{1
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
 (! ;; def=FStar.Math.Exp.fsti(25,4-26,32); use=FStar.Math.Exp.fsti(25,4-25,9)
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
; Encoding query formula : forall (x: FStar.Real.real) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) FStar.Math.Exp.exp x >. 0.0R
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Math.Exp.log_exp’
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
   ;; def=FStar.Math.Exp.fsti(24,0-26,32); use=FStar.Math.Exp.fsti(24,0-26,32)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.Real.real) (HasType @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(25,23-25,30)
      (or
       label_1
       ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(25,23-25,30)
       (Valid
        ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(25,23-25,30)
        (FStar.Real.op_Greater_Dot (FStar.Math.Exp.exp @x0) (BoxReal 0.0)))))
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

; QUERY ID: (FStar.Math.Exp.log_exp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Math.Exp.log (Term) Term)
(declare-fun FStar.Math.Exp.log0 (Term) Term)
(declare-fun FStar.Math.Exp.log0@tok () Term)
; x: rpos -> real
(declare-fun Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6 () Term)
(declare-fun Tm_refine_494550eb41d45e2fa288584b57c304f8 () Term)
; interpretation_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6
;;; Fact-ids: Name FStar.Math.Exp.log0; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(24,19-24,32); use=FStar.Math.Exp.fst(24,19-24,32)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6)
     (and
      ;; def=FStar.Math.Exp.fst(24,19-24,32); use=FStar.Math.Exp.fst(24,19-24,32)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 FStar.Math.Exp.rpos) (HasType (ApplyTT @x0 @x1) FStar.Real.real))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Math.Exp_interpretation_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6))
    :qid FStar.Math.Exp_interpretation_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6))
  :named FStar.Math.Exp_interpretation_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6))
; Equation for FStar.Math.Exp.log
;;; Fact-ids: Name FStar.Math.Exp.log; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(29,4-29,7); use=FStar.Math.Exp.fst(29,4-29,7)
  (forall ((@x0 Term))
   (! (= (FStar.Math.Exp.log @x0) (FStar.Math.Exp.log0 @x0))
    :pattern ((FStar.Math.Exp.log @x0))
    :qid equation_FStar.Math.Exp.log))
  :named equation_FStar.Math.Exp.log))
; Equation for FStar.Math.Exp.log0
;;; Fact-ids: Name FStar.Math.Exp.log0; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(24,4-24,8); use=FStar.Math.Exp.fst(24,4-24,8)
  (forall ((@x0 Term))
   (! (=
     (FStar.Math.Exp.log0 @x0)
     (ApplyTT
      (FStar.Functions.inverse_of_bij
       U_zero
       U_zero
       FStar.Real.real
       FStar.Math.Exp.rpos
       FStar.Math.Exp.exp0@tok)
      @x0))
    :pattern ((FStar.Math.Exp.log0 @x0))
    :qid equation_FStar.Math.Exp.log0))
  :named equation_FStar.Math.Exp.log0))
; function token typing
;;; Fact-ids: Name FStar.Math.Exp.log0; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(24,4-24,8); use=FStar.Math.Exp.fst(24,4-24,8)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.Math.Exp.log0@tok Tm_refine_494550eb41d45e2fa288584b57c304f8))
     ;; def=FStar.Math.Exp.fst(24,4-24,8); use=FStar.Math.Exp.fst(24,4-24,8)
     (forall ((@x1 Term))
      (! (= (ApplyTT FStar.Math.Exp.log0@tok @x1) (FStar.Math.Exp.log0 @x1))
       :pattern ((FStar.Math.Exp.log0 @x1))
       :qid function_token_typing_FStar.Math.Exp.log0.1)))
    :pattern ((ApplyTT @x0 FStar.Math.Exp.log0@tok))
    :qid function_token_typing_FStar.Math.Exp.log0))
  :named function_token_typing_FStar.Math.Exp.log0))
; haseq for Tm_refine_494550eb41d45e2fa288584b57c304f8
;;; Fact-ids: Name FStar.Math.Exp.log0; Namespace FStar.Math.Exp
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_494550eb41d45e2fa288584b57c304f8))
   (Valid (Prims.hasEq U_zero Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6)))
  :named haseqTm_refine_494550eb41d45e2fa288584b57c304f8))
; kinding_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6
;;; Fact-ids: Name FStar.Math.Exp.log0; Namespace FStar.Math.Exp
(assert
 (! (HasType Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6 (Tm_type U_zero))
  :named kinding_Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6))
; refinement_interpretation
;;; Fact-ids: Name FStar.Math.Exp.log0; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(24,11-24,96); use=FStar.Math.Exp.fst(24,11-24,96)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_494550eb41d45e2fa288584b57c304f8)
     (and
      (HasTypeFuel @u0 @x1 Tm_arrow_ca2e8d172e4eb0e8ab889c952a1b02f6)
      ;; def=FStar.Math.Exp.fst(24,35-24,43); use=FStar.Math.Exp.fst(24,35-24,43)
      (Valid
       ;; def=FStar.Math.Exp.fst(24,35-24,43); use=FStar.Math.Exp.fst(24,35-24,43)
       (FStar.Functions.is_bij U_zero U_zero FStar.Math.Exp.rpos FStar.Real.real @x1))
      ;; def=FStar.Math.Exp.fst(24,47-24,69); use=FStar.Math.Exp.fst(24,47-24,69)
      (Valid
       ;; def=FStar.Math.Exp.fst(24,47-24,69); use=FStar.Math.Exp.fst(24,47-24,69)
       (FStar.Functions.is_inverse_of
        U_zero
        U_zero
        FStar.Real.real
        FStar.Math.Exp.rpos
        @x1
        FStar.Math.Exp.exp0@tok))
      ;; def=FStar.Math.Exp.fst(24,73-24,95); use=FStar.Math.Exp.fst(24,73-24,95)
      (Valid
       ;; def=FStar.Math.Exp.fst(24,73-24,95); use=FStar.Math.Exp.fst(24,73-24,95)
       (FStar.Functions.is_inverse_of
        U_zero
        U_zero
        FStar.Math.Exp.rpos
        FStar.Real.real
        FStar.Math.Exp.exp0@tok
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_494550eb41d45e2fa288584b57c304f8))
    :qid refinement_interpretation_Tm_refine_494550eb41d45e2fa288584b57c304f8))
  :named refinement_interpretation_Tm_refine_494550eb41d45e2fa288584b57c304f8))
; refinement kinding
;;; Fact-ids: Name FStar.Math.Exp.log0; Namespace FStar.Math.Exp
(assert
 (! (HasType Tm_refine_494550eb41d45e2fa288584b57c304f8 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_494550eb41d45e2fa288584b57c304f8))
; Name-token correspondence
;;; Fact-ids: Name FStar.Math.Exp.log0; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(24,4-24,8); use=FStar.Math.Exp.fst(24,4-24,8)
  (forall ((@x0 Term))
   (! (= (ApplyTT FStar.Math.Exp.log0@tok @x0) (FStar.Math.Exp.log0 @x0))
    :pattern ((ApplyTT FStar.Math.Exp.log0@tok @x0))
    :qid token_correspondence_FStar.Math.Exp.log0))
  :named token_correspondence_FStar.Math.Exp.log0))
; free var typing
;;; Fact-ids: Name FStar.Math.Exp.log; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(29,4-29,7); use=FStar.Math.Exp.fst(29,4-29,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_refine_588475a4f32aab63f8300c00cddd4868)
     (HasType (FStar.Math.Exp.log @x0) FStar.Real.real))
    :pattern ((FStar.Math.Exp.log @x0))
    :qid typing_FStar.Math.Exp.log))
  :named typing_FStar.Math.Exp.log))
; free var typing
;;; Fact-ids: Name FStar.Math.Exp.log0; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fst(24,4-24,8); use=FStar.Math.Exp.fst(24,4-24,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Math.Exp.rpos) (HasType (FStar.Math.Exp.log0 @x0) FStar.Real.real))
    :pattern ((FStar.Math.Exp.log0 @x0))
    :qid typing_FStar.Math.Exp.log0))
  :named typing_FStar.Math.Exp.log0))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.Math.Exp.fst(45,4-46,32); use=FStar.Math.Exp.fst(47,4-47,38)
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
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.Math.Exp.log0@tok))
  :named @kick_partial_app_2bfaacd32ab1bd4666a7cdfe853dadfb))



; Encoding query formula : forall (x: FStar.Real.real).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *) FStar.Math.Exp.exp x >. 0.0R) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Math.Exp.log (FStar.Math.Exp.exp x) == x ==> p pure_result) ==>
;       FStar.Functions.is_inverse_of FStar.Math.Exp.log0 FStar.Math.Exp.exp0 /\
;       (forall (pure_result: Prims.unit).
;           FStar.Functions.is_inverse_of FStar.Math.Exp.log0 FStar.Math.Exp.exp0 ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let log_exp’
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
      (HasType @x0 FStar.Real.real)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Math.Exp.fst(47,4-47,38); use=FStar.Math.Exp.fst(47,4-47,38)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(45,23-45,30)
          (or
           label_1
           ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(47,4-47,38)
           (Valid
            ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(47,4-47,38)
            (FStar.Real.op_Greater_Dot (FStar.Math.Exp.exp @x0) (BoxReal 0.0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(47,4-47,38)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_2 (HasType @x2 Prims.unit))
               ;; def=FStar.Math.Exp.fst(45,19-45,35); use=FStar.Math.Exp.fst(47,4-47,38)
               (or
                label_3
                ;; def=FStar.Math.Exp.fst(45,19-45,35); use=FStar.Math.Exp.fst(47,4-47,38)
                (= (FStar.Math.Exp.log (FStar.Math.Exp.exp @x0)) @x0)))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(47,4-47,38)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(47,4-47,38)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(47,4-47,38)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(47,4-47,38)
                (ApplyTT @x1 @x2)))
             :qid @query.3)))
          ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Exp.fst(47,4-47,38)
          (and
           ;; def=FStar.Math.Exp.fst(47,11-47,38); use=FStar.Math.Exp.fst(47,11-47,38)
           (or
            label_4
            ;; def=FStar.Math.Exp.fst(47,11-47,38); use=FStar.Math.Exp.fst(47,11-47,38)
            (Valid
             ;; def=FStar.Math.Exp.fst(47,11-47,38); use=FStar.Math.Exp.fst(47,11-47,38)
             (FStar.Functions.is_inverse_of
              U_zero
              U_zero
              FStar.Real.real
              FStar.Math.Exp.rpos
              FStar.Math.Exp.log0@tok
              FStar.Math.Exp.exp0@tok)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(47,4-47,38)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.unit)
               ;; def=FStar.Math.Exp.fst(47,11-47,38); use=FStar.Math.Exp.fst(47,4-47,10)
               (Valid
                ;; def=FStar.Math.Exp.fst(47,11-47,38); use=FStar.Math.Exp.fst(47,4-47,10)
                (FStar.Functions.is_inverse_of
                 U_zero
                 U_zero
                 FStar.Real.real
                 FStar.Math.Exp.rpos
                 FStar.Math.Exp.log0@tok
                 FStar.Math.Exp.exp0@tok)))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(47,4-47,38)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(47,4-47,38)
               (ApplyTT @x1 @x2)))
             :qid @query.4))))
         :qid @query.2))))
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

; QUERY ID: (FStar.Math.Exp.log_exp, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Math.Exp.log_exp
;;; Fact-ids: Name FStar.Math.Exp.log_exp; Namespace FStar.Math.Exp
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Real.real)
     ;; def=FStar.Math.Exp.fsti(25,19-25,35); use=FStar.Math.Exp.fst(44,4-44,11)
     (= (FStar.Math.Exp.log (FStar.Math.Exp.exp @x0)) @x0))
    :pattern ((FStar.Math.Exp.log (FStar.Math.Exp.exp @x0)))
    :qid lemma_FStar.Math.Exp.log_exp))
  :named lemma_FStar.Math.Exp.log_exp))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.Math.Exp.log0@tok))
  :named @kick_partial_app_2bfaacd32ab1bd4666a7cdfe853dadfb))



; Encoding query formula : forall (x: FStar.Real.real{x >. 0.0R}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Math.Exp.exp (FStar.Math.Exp.log x) == x ==> p pure_result) ==>
;     FStar.Functions.is_inverse_of FStar.Math.Exp.log0 FStar.Math.Exp.exp0 /\
;     (forall (pure_result: Prims.unit).
;         FStar.Functions.is_inverse_of FStar.Math.Exp.log0 FStar.Math.Exp.exp0 ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let exp_log’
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
      (HasType @x0 Tm_refine_588475a4f32aab63f8300c00cddd4868)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(52,4-52,38)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Math.Exp.fst(50,19-50,35); use=FStar.Math.Exp.fst(52,4-52,38)
              (or
               label_2
               ;; def=FStar.Math.Exp.fst(50,19-50,35); use=FStar.Math.Exp.fst(52,4-52,38)
               (= (FStar.Math.Exp.exp (FStar.Math.Exp.log @x0)) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(52,4-52,38)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(52,4-52,38)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(52,4-52,38)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(52,4-52,38)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Exp.fst(52,4-52,38)
         (and
          ;; def=FStar.Math.Exp.fst(52,11-52,38); use=FStar.Math.Exp.fst(52,11-52,38)
          (or
           label_3
           ;; def=FStar.Math.Exp.fst(52,11-52,38); use=FStar.Math.Exp.fst(52,11-52,38)
           (Valid
            ;; def=FStar.Math.Exp.fst(52,11-52,38); use=FStar.Math.Exp.fst(52,11-52,38)
            (FStar.Functions.is_inverse_of
             U_zero
             U_zero
             FStar.Real.real
             FStar.Math.Exp.rpos
             FStar.Math.Exp.log0@tok
             FStar.Math.Exp.exp0@tok)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(52,4-52,38)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.unit)
              ;; def=FStar.Math.Exp.fst(52,11-52,38); use=FStar.Math.Exp.fst(52,4-52,10)
              (Valid
               ;; def=FStar.Math.Exp.fst(52,11-52,38); use=FStar.Math.Exp.fst(52,4-52,10)
               (FStar.Functions.is_inverse_of
                U_zero
                U_zero
                FStar.Real.real
                FStar.Math.Exp.rpos
                FStar.Math.Exp.log0@tok
                FStar.Math.Exp.exp0@tok)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(52,4-52,38)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(52,4-52,38)
              (ApplyTT @x1 @x2)))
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

; QUERY ID: (FStar.Math.Exp.exp_log, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
 (! ;; def=FStar.Math.Exp.fsti(33,4-34,33); use=FStar.Math.Exp.fsti(33,4-33,9)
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
; Encoding query formula : forall (x: FStar.Real.real) (y: FStar.Real.real) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) ~(FStar.Math.Exp.exp y == 0.0R)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Math.Exp.exp_sub’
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
   ;; def=FStar.Math.Exp.fsti(32,0-34,33); use=FStar.Math.Exp.fsti(32,0-34,33)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 FStar.Real.real)
       (HasType @x1 FStar.Real.real)
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fsti(33,44-33,49)
      (or
       label_1
       ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fsti(33,44-33,49)
       (not
        ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fsti(33,44-33,49)
        (= (FStar.Math.Exp.exp @x1) (BoxReal 0.0)))))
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

; QUERY ID: (FStar.Math.Exp.exp_sub, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Plus_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Slash_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Star_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Subtraction_Dot (Term Term) Term)
(declare-fun Tm_refine_9e0f88e4acb351412af94f4da769e2c3 () Term)
; haseq for Tm_refine_9e0f88e4acb351412af94f4da769e2c3
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_9e0f88e4acb351412af94f4da769e2c3))
; Lemma: FStar.Math.Exp.exp_add
;;; Fact-ids: Name FStar.Math.Exp.exp_add; Namespace FStar.Math.Exp
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     ;; def=FStar.Math.Exp.fsti(21,19-21,49); use=FStar.Math.Exp.fst(39,4-39,11)
     (=
      (FStar.Math.Exp.exp (FStar.Real.op_Plus_Dot @x0 @x1))
      (FStar.Real.op_Star_Dot (FStar.Math.Exp.exp @x0) (FStar.Math.Exp.exp @x1))))
    :pattern ((FStar.Math.Exp.exp (FStar.Real.op_Plus_Dot @x0 @x1)))
    :qid lemma_FStar.Math.Exp.exp_add))
  :named lemma_FStar.Math.Exp.exp_add))
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal (+ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Plus_Dot))
  :named primitive_FStar.Real.op_Plus_Dot))
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,6-39,8); use=FStar.Real.fsti(39,6-39,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxReal_proj_0 @x1) 0))
     (= (FStar.Real.op_Slash_Dot @x0 @x1) (BoxReal (/ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))))
    :pattern ((FStar.Real.op_Slash_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Slash_Dot))
  :named primitive_FStar.Real.op_Slash_Dot))
;;; Fact-ids: Name FStar.Real.op_Star_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(38,6-38,8); use=FStar.Real.fsti(38,6-38,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Star_Dot @x0 @x1) (BoxReal (* (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Star_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Star_Dot))
  :named primitive_FStar.Real.op_Star_Dot))
;;; Fact-ids: Name FStar.Real.op_Subtraction_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(37,6-37,8); use=FStar.Real.fsti(37,6-37,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Real.op_Subtraction_Dot @x0 @x1)
     (BoxReal (- (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Subtraction_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Subtraction_Dot))
  :named primitive_FStar.Real.op_Subtraction_Dot))
; refinement_interpretation
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,21-39,39); use=FStar.Real.fsti(39,21-39,39)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3)
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Real.fsti(39,28-39,38)
      (not
       ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Real.fsti(39,28-39,38)
       (= @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
    :qid refinement_interpretation_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
  :named refinement_interpretation_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
; refinement kinding
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (HasType Tm_refine_9e0f88e4acb351412af94f4da769e2c3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Plus_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Plus_Dot))
  :named typing_FStar.Real.op_Plus_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,6-39,8); use=FStar.Real.fsti(39,6-39,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
     (HasType (FStar.Real.op_Slash_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Slash_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Slash_Dot))
  :named typing_FStar.Real.op_Slash_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Star_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(38,6-38,8); use=FStar.Real.fsti(38,6-38,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Star_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Star_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Star_Dot))
  :named typing_FStar.Real.op_Star_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Subtraction_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(37,6-37,8); use=FStar.Real.fsti(37,6-37,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Subtraction_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Subtraction_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Subtraction_Dot))
  :named typing_FStar.Real.op_Subtraction_Dot))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.Math.Exp.fst(55,4-56,33); use=FStar.Math.Exp.fst(57,4-60,6)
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
; Encoding query formula : forall (x: FStar.Real.real) (y: FStar.Real.real).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *) ~(FStar.Math.Exp.exp y == 0.0R)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Math.Exp.exp (x -. y) == FStar.Math.Exp.exp x /. FStar.Math.Exp.exp y ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           FStar.Math.Exp.exp (x +. (0.0R -. y)) ==
;           FStar.Math.Exp.exp x *. FStar.Math.Exp.exp (0.0R -. y) ==>
;           (forall (pure_result: Prims.unit).
;               FStar.Math.Exp.exp (0.0R -. y +. y) ==
;               FStar.Math.Exp.exp (0.0R -. y) *. FStar.Math.Exp.exp y ==>
;               (forall (pure_result: Prims.unit).
;                   FStar.Math.Exp.exp 0.0R == 1.0R ==>
;                   (forall (any_result: Prims.unit). p any_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let exp_sub’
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
      (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Math.Exp.fst(57,4-60,6); use=FStar.Math.Exp.fst(57,4-60,6)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fst(55,44-55,49)
          (or
           label_1
           ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fst(57,4-60,6)
           (not
            ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fst(57,4-60,6)
            (= (FStar.Math.Exp.exp @x1) (BoxReal 0.0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(57,4-60,6)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_2 (HasType @x3 Prims.unit))
               ;; def=FStar.Math.Exp.fst(55,19-55,49); use=FStar.Math.Exp.fst(57,4-60,6)
               (or
                label_3
                ;; def=FStar.Math.Exp.fst(55,19-55,49); use=FStar.Math.Exp.fst(57,4-60,6)
                (=
                 (FStar.Math.Exp.exp (FStar.Real.op_Subtraction_Dot @x0 @x1))
                 (FStar.Real.op_Slash_Dot (FStar.Math.Exp.exp @x0) (FStar.Math.Exp.exp @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(57,4-60,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(57,4-60,6)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(57,4-60,6)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(57,4-60,6)
                (ApplyTT @x2 @x3)))
             :qid @query.3)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(57,4-57,11)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.Math.Exp.fsti(21,19-21,49); use=FStar.Math.Exp.fst(57,4-57,11)
              (=
               (FStar.Math.Exp.exp
                (FStar.Real.op_Plus_Dot @x0 (FStar.Real.op_Subtraction_Dot (BoxReal 0.0) @x1)))
               (FStar.Real.op_Star_Dot
                (FStar.Math.Exp.exp @x0)
                (FStar.Math.Exp.exp (FStar.Real.op_Subtraction_Dot (BoxReal 0.0) @x1)))))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(58,4-58,11)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.unit)
                 ;; def=FStar.Math.Exp.fsti(21,19-21,49); use=FStar.Math.Exp.fst(58,4-58,11)
                 (=
                  (FStar.Math.Exp.exp
                   (FStar.Real.op_Plus_Dot (FStar.Real.op_Subtraction_Dot (BoxReal 0.0) @x1) @x1))
                  (FStar.Real.op_Star_Dot
                   (FStar.Math.Exp.exp (FStar.Real.op_Subtraction_Dot (BoxReal 0.0) @x1))
                   (FStar.Math.Exp.exp @x1))))
                ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(59,4-59,12)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 Prims.unit)
                    ;; def=FStar.Math.Exp.fsti(18,10-18,28); use=FStar.Math.Exp.fst(59,4-59,12)
                    (= (FStar.Math.Exp.exp (BoxReal 0.0)) (BoxReal 1.0)))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(57,4-60,6)
                   (forall ((@x6 Term))
                    (! (implies
                      (HasType @x6 Prims.unit)
                      ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Exp.fst(57,4-60,6)
                      (Valid
                       ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Exp.fst(57,4-60,6)
                       (ApplyTT @x2 @x6)))
                     :qid @query.7)))
                  :qid @query.6)))
               :qid @query.5)))
            :qid @query.4)))
         :qid @query.2))))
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

; QUERY ID: (FStar.Math.Exp.exp_sub, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_94a7b25c06e6ec376d6871f4b78222bd (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Exp.fsti(36,12-36,48); use=FStar.Math.Exp.fsti(36,12-36,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_94a7b25c06e6ec376d6871f4b78222bd))
  :named refinement_kinding_Tm_refine_94a7b25c06e6ec376d6871f4b78222bd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Exp.fsti(36,12-36,48); use=FStar.Math.Exp.fsti(36,12-36,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=FStar.Math.Exp.fsti(36,24-36,33); use=FStar.Math.Exp.fsti(36,24-36,33)
      (Valid
       ;; def=FStar.Math.Exp.fsti(36,24-36,33); use=FStar.Math.Exp.fsti(36,24-36,33)
       (FStar.Real.op_Greater_Dot @x2 (BoxReal 0.0)))
      ;; def=FStar.Math.Exp.fsti(36,37-36,46); use=FStar.Math.Exp.fsti(36,37-36,46)
      (Valid
       ;; def=FStar.Math.Exp.fsti(36,37-36,46); use=FStar.Math.Exp.fsti(36,37-36,46)
       (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x2)))
    :qid refinement_interpretation_Tm_refine_94a7b25c06e6ec376d6871f4b78222bd))
  :named refinement_interpretation_Tm_refine_94a7b25c06e6ec376d6871f4b78222bd))
; haseq for Tm_refine_94a7b25c06e6ec376d6871f4b78222bd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Exp.fsti(36,12-36,48); use=FStar.Math.Exp.fsti(36,12-36,48)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0)))
     (Valid (Prims.hasEq U_zero FStar.Real.real)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0))))
    :qid haseqTm_refine_94a7b25c06e6ec376d6871f4b78222bd))
  :named haseqTm_refine_94a7b25c06e6ec376d6871f4b78222bd))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Exp.fsti(37,4-38,33); use=FStar.Math.Exp.fsti(37,4-37,9)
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

; Encoding query formula : forall (x: FStar.Real.real)
;   (y: FStar.Real.real{x >. 0.0R /\ y >. 0.0R})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   x *. y >. 0.0R /\
;   (forall (return_val: x: FStar.Real.real{x >. 0.0R}).
;       return_val == x *. y ==>
;       (forall (any_result: FStar.Real.real).
;           FStar.Math.Exp.log (x *. y) == any_result ==>
;           x >. 0.0R /\
;           (forall (any_result: FStar.Real.real).
;               x == any_result ==>
;               (forall (any_result: FStar.Real.real).
;                   FStar.Math.Exp.log x == any_result ==> x >. 0.0R /\ y >. 0.0R ==> y >. 0.0R))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Math.Exp.log_mul’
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
   ;; def=FStar.Math.Exp.fsti(36,0-38,33); use=FStar.Math.Exp.fsti(36,0-38,33)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 FStar.Real.real)
       (HasType @x1 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0))
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fsti(37,19-37,49)
      (and
       ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(37,23-37,31)
       (or
        label_1
        ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(37,23-37,31)
        (Valid
         ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(37,23-37,31)
         (FStar.Real.op_Greater_Dot (FStar.Real.op_Star_Dot @x0 @x1) (BoxReal 0.0))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Exp.fsti(37,19-37,49)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Tm_refine_588475a4f32aab63f8300c00cddd4868)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Exp.fsti(37,19-37,49)
           (= @x3 (FStar.Real.op_Star_Dot @x0 @x1)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fsti(37,19-37,49)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 FStar.Real.real)
              ;; def=Prims.fst(160,41-160,42); use=FStar.Math.Exp.fsti(37,19-37,49)
              (= (FStar.Math.Exp.log (FStar.Real.op_Star_Dot @x0 @x1)) @x4))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fsti(37,19-37,49)
             (and
              ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(37,39-37,40)
              (or
               label_2
               ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(37,39-37,40)
               (Valid
                ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(37,39-37,40)
                (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fsti(37,19-37,49)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 FStar.Real.real)
                  ;; def=FStar.Math.Exp.fsti(9,9-36,14); use=FStar.Math.Exp.fsti(37,19-37,49)
                  (= @x0 @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fsti(37,19-37,49)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 FStar.Real.real)
                     ;; def=FStar.Math.Exp.fsti(37,19-37,49); use=FStar.Math.Exp.fsti(37,19-37,49)
                     (= (FStar.Math.Exp.log @x0) @x6)
                     ;; def=FStar.Math.Exp.fsti(36,24-36,33); use=FStar.Math.Exp.fsti(37,48-37,49)
                     (Valid
                      ;; def=FStar.Math.Exp.fsti(36,24-36,33); use=FStar.Math.Exp.fsti(37,48-37,49)
                      (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0)))
                     ;; def=FStar.Math.Exp.fsti(36,37-36,46); use=FStar.Math.Exp.fsti(37,48-37,49)
                     (Valid
                      ;; def=FStar.Math.Exp.fsti(36,37-36,46); use=FStar.Math.Exp.fsti(37,48-37,49)
                      (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0))))
                    ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(37,48-37,49)
                    (or
                     label_3
                     ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(37,48-37,49)
                     (Valid
                      ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(37,48-37,49)
                      (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
                   :qid @query.4)))
                :qid @query.3))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Math.Exp.log_mul, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Math.Exp.exp_log
;;; Fact-ids: Name FStar.Math.Exp.exp_log; Namespace FStar.Math.Exp
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_refine_588475a4f32aab63f8300c00cddd4868)
     ;; def=FStar.Math.Exp.fsti(29,19-29,35); use=FStar.Math.Exp.fst(49,4-49,11)
     (= (FStar.Math.Exp.exp (FStar.Math.Exp.log @x0)) @x0))
    :pattern ((FStar.Math.Exp.exp (FStar.Math.Exp.log @x0)))
    :qid lemma_FStar.Math.Exp.exp_log))
  :named lemma_FStar.Math.Exp.exp_log))
(push) ;; push{1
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
(declare-fun Tm_refine_94a7b25c06e6ec376d6871f4b78222bd (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Exp.fst(62,12-62,48); use=FStar.Math.Exp.fst(62,12-62,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_94a7b25c06e6ec376d6871f4b78222bd))
  :named refinement_kinding_Tm_refine_94a7b25c06e6ec376d6871f4b78222bd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Exp.fst(62,12-62,48); use=FStar.Math.Exp.fst(62,12-62,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=FStar.Math.Exp.fst(62,24-62,33); use=FStar.Math.Exp.fst(62,24-62,33)
      (Valid
       ;; def=FStar.Math.Exp.fst(62,24-62,33); use=FStar.Math.Exp.fst(62,24-62,33)
       (FStar.Real.op_Greater_Dot @x2 (BoxReal 0.0)))
      ;; def=FStar.Math.Exp.fst(62,37-62,46); use=FStar.Math.Exp.fst(62,37-62,46)
      (Valid
       ;; def=FStar.Math.Exp.fst(62,37-62,46); use=FStar.Math.Exp.fst(62,37-62,46)
       (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x2)))
    :qid refinement_interpretation_Tm_refine_94a7b25c06e6ec376d6871f4b78222bd))
  :named refinement_interpretation_Tm_refine_94a7b25c06e6ec376d6871f4b78222bd))
; haseq for Tm_refine_94a7b25c06e6ec376d6871f4b78222bd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Exp.fst(62,12-62,48); use=FStar.Math.Exp.fst(62,12-62,48)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0)))
     (Valid (Prims.hasEq U_zero FStar.Real.real)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0))))
    :qid haseqTm_refine_94a7b25c06e6ec376d6871f4b78222bd))
  :named haseqTm_refine_94a7b25c06e6ec376d6871f4b78222bd))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Exp.fst(63,4-64,33); use=FStar.Math.Exp.fst(65,4-66,6)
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



; Encoding query formula : forall (x: FStar.Real.real) (y: FStar.Real.real{x >. 0.0R /\ y >. 0.0R}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       x *. y >. 0.0R /\
;       (forall (return_val: x: FStar.Real.real{x >. 0.0R}).
;           return_val == x *. y ==>
;           (forall (any_result: FStar.Real.real).
;               FStar.Math.Exp.log (x *. y) == any_result ==>
;               x >. 0.0R /\
;               (forall (any_result: FStar.Real.real).
;                   x == any_result ==>
;                   (forall (any_result: FStar.Real.real).
;                       FStar.Math.Exp.log x == any_result ==> x >. 0.0R /\ y >. 0.0R ==> y >. 0.0R)))
;       )) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Math.Exp.log (x *. y) == FStar.Math.Exp.log x +. FStar.Math.Exp.log y ==>
;           p pure_result) ==>
;       x >. 0.0R /\
;       (forall (any_result: FStar.Real.real).
;           x == any_result ==>
;           (forall (any_result: FStar.Real.real).
;               FStar.Math.Exp.log x == any_result ==>
;               (x >. 0.0R /\ y >. 0.0R ==> y >. 0.0R) /\
;               (forall (any_result: y: FStar.Real.real{x >. 0.0R /\ y >. 0.0R}).
;                   y == any_result ==>
;                   (forall (any_result: FStar.Real.real).
;                       FStar.Math.Exp.log y == any_result ==>
;                       (forall (any_result: FStar.Real.real).
;                           FStar.Math.Exp.log x +. FStar.Math.Exp.log y == any_result ==>
;                           (forall (any_result: FStar.Real.real).
;                               FStar.Math.Exp.exp (FStar.Math.Exp.log x +. FStar.Math.Exp.log y) ==
;                               any_result ==>
;                               x >. 0.0R /\
;                               (forall (any_result: FStar.Real.real).
;                                   x == any_result ==>
;                                   (forall (any_result: FStar.Real.real).
;                                       FStar.Math.Exp.log x == any_result ==>
;                                       (forall (any_result: FStar.Real.real).
;                                           FStar.Math.Exp.exp (FStar.Math.Exp.log x) == any_result ==>
;                                           (x >. 0.0R /\ y >. 0.0R ==> y >. 0.0R) /\
;                                           (forall (any_result:
;                                               y: FStar.Real.real{x >. 0.0R /\ y >. 0.0R}).
;                                               y == any_result ==>
;                                               (forall (any_result: FStar.Real.real).
;                                                   FStar.Math.Exp.log y == any_result ==>
;                                                   (forall (any_result: FStar.Real.real).
;                                                       FStar.Math.Exp.exp (FStar.Math.Exp.log y) ==
;                                                       any_result ==>
;                                                       (forall (any_result: FStar.Real.real).
;                                                           FStar.Math.Exp.exp (FStar.Math.Exp.log x) *.
;                                                           FStar.Math.Exp.exp (FStar.Math.Exp.log y) ==
;                                                           any_result ==>
;                                                           (forall (any_result: Prims.prop).
;                                                               FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                     x +.
;                                                                   FStar.Math.Exp.log y) ==
;                                                               FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                     x) *.
;                                                               FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                     y) ==
;                                                               any_result ==>
;                                                               FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                     x +.
;                                                                   FStar.Math.Exp.log y) ==
;                                                               FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                     x) *.
;                                                               FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                     y) /\
;                                                               (forall (pure_result: Prims.unit).
;                                                                   FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                         x +.
;                                                                       FStar.Math.Exp.log y) ==
;                                                                   FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                         x) *.
;                                                                   FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                         y) ==>
;                                                                   (forall (any_result: Prims.unit).
;                                                                       p any_result)))))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let log_mul’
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
       (HasType @x0 FStar.Real.real)
       (HasType @x1 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Math.Exp.fst(65,4-66,6); use=FStar.Math.Exp.fst(65,4-66,6)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(65,4-66,6)
          (and
           ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(63,23-63,31)
           (or
            label_1
            ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,4-66,6)
            (Valid
             ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,4-66,6)
             (FStar.Real.op_Greater_Dot (FStar.Real.op_Star_Dot @x0 @x1) (BoxReal 0.0))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Exp.fst(65,4-66,6)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Tm_refine_588475a4f32aab63f8300c00cddd4868)
               ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Exp.fst(65,4-66,6)
               (= @x3 (FStar.Real.op_Star_Dot @x0 @x1)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 FStar.Real.real)
                  ;; def=Prims.fst(160,41-160,42); use=FStar.Math.Exp.fst(65,4-66,6)
                  (= (FStar.Math.Exp.log (FStar.Real.op_Star_Dot @x0 @x1)) @x4))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(65,4-66,6)
                 (and
                  ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(63,39-63,40)
                  (or
                   label_2
                   ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,4-66,6)
                   (Valid
                    ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,4-66,6)
                    (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 FStar.Real.real)
                      ;; def=FStar.Math.Exp.fsti(9,9-9,10); use=FStar.Math.Exp.fst(65,4-66,6)
                      (= @x0 @x5))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 FStar.Real.real)
                         ;; def=FStar.Math.Exp.fst(63,19-63,49); use=FStar.Math.Exp.fst(65,4-66,6)
                         (= (FStar.Math.Exp.log @x0) @x6)
                         ;; def=FStar.Math.Exp.fst(62,24-62,33); use=FStar.Math.Exp.fst(65,4-66,6)
                         (Valid
                          ;; def=FStar.Math.Exp.fst(62,24-62,33); use=FStar.Math.Exp.fst(65,4-66,6)
                          (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0)))
                         ;; def=FStar.Math.Exp.fst(62,37-62,46); use=FStar.Math.Exp.fst(65,4-66,6)
                         (Valid
                          ;; def=FStar.Math.Exp.fst(62,37-62,46); use=FStar.Math.Exp.fst(65,4-66,6)
                          (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0))))
                        ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(63,48-63,49)
                        (or
                         label_3
                         ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,4-66,6)
                         (Valid
                          ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,4-66,6)
                          (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
                       :qid @query.5)))
                    :qid @query.4))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(65,4-66,6)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_4 (HasType @x3 Prims.unit))
               ;; def=FStar.Math.Exp.fst(63,19-63,49); use=FStar.Math.Exp.fst(65,4-66,6)
               (or
                label_5
                ;; def=FStar.Math.Exp.fst(63,19-63,49); use=FStar.Math.Exp.fst(65,4-66,6)
                (=
                 (FStar.Math.Exp.log (FStar.Real.op_Star_Dot @x0 @x1))
                 (FStar.Real.op_Plus_Dot (FStar.Math.Exp.log @x0) (FStar.Math.Exp.log @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(65,4-66,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(65,4-66,6)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(65,4-66,6)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(65,4-66,6)
                (ApplyTT @x2 @x3)))
             :qid @query.7)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(65,4-66,6)
          (and
           ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,21-65,22)
           (or
            label_6
            ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,21-65,22)
            (Valid
             ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,21-65,22)
             (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 FStar.Real.real)
               ;; def=FStar.Math.Exp.fsti(9,9-9,10); use=FStar.Math.Exp.fst(65,4-66,6)
               (= @x0 @x3))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 FStar.Real.real)
                  ;; def=FStar.Math.Exp.fst(65,4-66,6); use=FStar.Math.Exp.fst(65,4-66,6)
                  (= (FStar.Math.Exp.log @x0) @x4))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(65,4-66,6)
                 (and
                  (implies
                   ;; def=FStar.Math.Exp.fst(62,24-62,46); use=FStar.Math.Exp.fst(65,30-65,31)
                   (and
                    ;; def=FStar.Math.Exp.fst(62,24-62,33); use=FStar.Math.Exp.fst(65,30-65,31)
                    (Valid
                     ;; def=FStar.Math.Exp.fst(62,24-62,33); use=FStar.Math.Exp.fst(65,30-65,31)
                     (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0)))
                    ;; def=FStar.Math.Exp.fst(62,37-62,46); use=FStar.Math.Exp.fst(65,30-65,31)
                    (Valid
                     ;; def=FStar.Math.Exp.fst(62,37-62,46); use=FStar.Math.Exp.fst(65,30-65,31)
                     (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0))))
                   ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,30-65,31)
                   (or
                    label_7
                    ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,30-65,31)
                    (Valid
                     ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,30-65,31)
                     (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0))
                      ;; def=FStar.Math.Exp.fsti(9,9-9,10); use=FStar.Math.Exp.fst(65,4-66,6)
                      (= @x1 @x5))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 FStar.Real.real)
                         ;; def=FStar.Math.Exp.fst(65,4-66,6); use=FStar.Math.Exp.fst(65,4-66,6)
                         (= (FStar.Math.Exp.log @x1) @x6))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 FStar.Real.real)
                            ;; def=FStar.Math.Exp.fsti(6,9-6,10); use=FStar.Math.Exp.fst(65,4-66,6)
                            (=
                             (FStar.Real.op_Plus_Dot
                              (FStar.Math.Exp.log @x0)
                              (FStar.Math.Exp.log @x1))
                             @x7))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                           (forall ((@x8 Term))
                            (! (implies
                              (and
                               (HasType @x8 FStar.Real.real)
                               ;; def=Prims.fst(160,41-160,42); use=FStar.Math.Exp.fst(65,4-66,6)
                               (=
                                (FStar.Math.Exp.exp
                                 (FStar.Real.op_Plus_Dot
                                  (FStar.Math.Exp.log @x0)
                                  (FStar.Math.Exp.log @x1)))
                                @x8))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(65,4-66,6)
                              (and
                               ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,45-65,46)
                               (or
                                label_8
                                ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,45-65,46)
                                (Valid
                                 ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,45-65,46)
                                 (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0))))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                               (forall ((@x9 Term))
                                (! (implies
                                  (and
                                   (HasType @x9 FStar.Real.real)
                                   ;; def=FStar.Math.Exp.fsti(9,9-9,10); use=FStar.Math.Exp.fst(65,4-66,6)
                                   (= @x0 @x9))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                                  (forall ((@x10 Term))
                                   (! (implies
                                     (and
                                      (HasType @x10 FStar.Real.real)
                                      ;; def=FStar.Math.Exp.fsti(6,9-6,10); use=FStar.Math.Exp.fst(65,4-66,6)
                                      (= (FStar.Math.Exp.log @x0) @x10))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                                     (forall ((@x11 Term))
                                      (! (implies
                                        (and
                                         (HasType @x11 FStar.Real.real)
                                         ;; def=FStar.Math.Exp.fst(65,4-66,6); use=FStar.Math.Exp.fst(65,4-66,6)
                                         (= (FStar.Math.Exp.exp (FStar.Math.Exp.log @x0)) @x11))
                                        ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(65,4-66,6)
                                        (and
                                         (implies
                                          ;; def=FStar.Math.Exp.fst(62,24-62,46); use=FStar.Math.Exp.fst(65,60-65,61)
                                          (and
                                           ;; def=FStar.Math.Exp.fst(62,24-62,33); use=FStar.Math.Exp.fst(65,60-65,61)
                                           (Valid
                                            ;; def=FStar.Math.Exp.fst(62,24-62,33); use=FStar.Math.Exp.fst(65,60-65,61)
                                            (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0)))
                                           ;; def=FStar.Math.Exp.fst(62,37-62,46); use=FStar.Math.Exp.fst(65,60-65,61)
                                           (Valid
                                            ;; def=FStar.Math.Exp.fst(62,37-62,46); use=FStar.Math.Exp.fst(65,60-65,61)
                                            (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0))))
                                          ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,60-65,61)
                                          (or
                                           label_9
                                           ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,60-65,61)
                                           (Valid
                                            ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(65,60-65,61)
                                            (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
                                         ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                                         (forall ((@x12 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x12
                                              (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0))
                                             ;; def=FStar.Math.Exp.fsti(9,9-9,10); use=FStar.Math.Exp.fst(65,4-66,6)
                                             (= @x1 @x12))
                                            ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                                            (forall ((@x13 Term))
                                             (! (implies
                                               (and
                                                (HasType @x13 FStar.Real.real)
                                                ;; def=FStar.Math.Exp.fsti(6,9-6,10); use=FStar.Math.Exp.fst(65,4-66,6)
                                                (= (FStar.Math.Exp.log @x1) @x13))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                                               (forall ((@x14 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x14 FStar.Real.real)
                                                   ;; def=FStar.Math.Exp.fst(65,4-66,6); use=FStar.Math.Exp.fst(65,4-66,6)
                                                   (=
                                                    (FStar.Math.Exp.exp (FStar.Math.Exp.log @x1))
                                                    @x14))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                                                  (forall ((@x15 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x15 FStar.Real.real)
                                                      ;; def=Prims.fst(160,48-160,49); use=FStar.Math.Exp.fst(65,4-66,6)
                                                      (=
                                                       (FStar.Real.op_Star_Dot
                                                        (FStar.Math.Exp.exp (FStar.Math.Exp.log @x0))
                                                        (FStar.Math.Exp.exp (FStar.Math.Exp.log @x1)))
                                                       @x15))
                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                                                     (forall ((@x16 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x16 Prims.prop)
                                                         ;; def=Prims.fst(620,13-620,14); use=FStar.Math.Exp.fst(65,4-66,6)
                                                         (=
                                                          (Prims.eq2
                                                           U_zero
                                                           FStar.Real.real
                                                           (FStar.Math.Exp.exp
                                                            (FStar.Real.op_Plus_Dot
                                                             (FStar.Math.Exp.log @x0)
                                                             (FStar.Math.Exp.log @x1)))
                                                           (FStar.Real.op_Star_Dot
                                                            (FStar.Math.Exp.exp
                                                             (FStar.Math.Exp.log @x0))
                                                            (FStar.Math.Exp.exp
                                                             (FStar.Math.Exp.log @x1))))
                                                          @x16))
                                                        ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Exp.fst(65,4-65,10)
                                                        (and
                                                         ;; def=FStar.Math.Exp.fst(65,11-65,63); use=FStar.Math.Exp.fst(65,4-65,10)
                                                         (or
                                                          label_10
                                                          ;; def=FStar.Math.Exp.fst(65,11-65,63); use=FStar.Math.Exp.fst(65,4-65,10)
                                                          (=
                                                           (FStar.Math.Exp.exp
                                                            (FStar.Real.op_Plus_Dot
                                                             (FStar.Math.Exp.log @x0)
                                                             (FStar.Math.Exp.log @x1)))
                                                           (FStar.Real.op_Star_Dot
                                                            (FStar.Math.Exp.exp
                                                             (FStar.Math.Exp.log @x0))
                                                            (FStar.Math.Exp.exp
                                                             (FStar.Math.Exp.log @x1)))))
                                                         ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(65,4-65,10)
                                                         (forall ((@x17 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType @x17 Prims.unit)
                                                             ;; def=FStar.Math.Exp.fst(65,11-65,63); use=FStar.Math.Exp.fst(65,4-65,10)
                                                             (=
                                                              (FStar.Math.Exp.exp
                                                               (FStar.Real.op_Plus_Dot
                                                                (FStar.Math.Exp.log @x0)
                                                                (FStar.Math.Exp.log @x1)))
                                                              (FStar.Real.op_Star_Dot
                                                               (FStar.Math.Exp.exp
                                                                (FStar.Math.Exp.log @x0))
                                                               (FStar.Math.Exp.exp
                                                                (FStar.Math.Exp.log @x1)))))
                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                                                            (forall ((@x18 Term))
                                                             (! (implies
                                                               (HasType @x18 Prims.unit)
                                                               ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                                                               (Valid
                                                                ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Exp.fst(65,4-66,6)
                                                                (ApplyTT @x2 @x18)))
                                                              :qid @query.23)))
                                                           :qid @query.22))))
                                                       :qid @query.21)))
                                                    :qid @query.20)))
                                                 :qid @query.19)))
                                              :qid @query.18)))
                                           :qid @query.17))))
                                       :qid @query.16)))
                                    :qid @query.15)))
                                 :qid @query.14))))
                             :qid @query.13)))
                          :qid @query.12)))
                       :qid @query.11)))
                    :qid @query.10))))
                :qid @query.9)))
             :qid @query.8))))
         :qid @query.6))))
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

; QUERY ID: (FStar.Math.Exp.log_mul, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_94a7b25c06e6ec376d6871f4b78222bd (Term) Term)
; haseq for Tm_refine_94a7b25c06e6ec376d6871f4b78222bd
;;; Fact-ids: Name FStar.Math.Exp.log_mul; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fsti(36,12-36,48); use=FStar.Math.Exp.fst(62,4-62,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0)))
     (Valid (Prims.hasEq U_zero FStar.Real.real)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0))))
    :qid haseqTm_refine_94a7b25c06e6ec376d6871f4b78222bd))
  :named haseqTm_refine_94a7b25c06e6ec376d6871f4b78222bd))
; refinement_interpretation
;;; Fact-ids: Name FStar.Math.Exp.log_mul; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fsti(36,12-36,48); use=FStar.Math.Exp.fst(62,4-62,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=FStar.Math.Exp.fsti(36,24-36,33); use=FStar.Math.Exp.fst(62,4-62,11)
      (Valid
       ;; def=FStar.Math.Exp.fsti(36,24-36,33); use=FStar.Math.Exp.fst(62,4-62,11)
       (FStar.Real.op_Greater_Dot @x2 (BoxReal 0.0)))
      ;; def=FStar.Math.Exp.fsti(36,37-36,46); use=FStar.Math.Exp.fst(62,4-62,11)
      (Valid
       ;; def=FStar.Math.Exp.fsti(36,37-36,46); use=FStar.Math.Exp.fst(62,4-62,11)
       (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x2)))
    :qid refinement_interpretation_Tm_refine_94a7b25c06e6ec376d6871f4b78222bd))
  :named refinement_interpretation_Tm_refine_94a7b25c06e6ec376d6871f4b78222bd))
; refinement kinding
;;; Fact-ids: Name FStar.Math.Exp.log_mul; Namespace FStar.Math.Exp
(assert
 (! ;; def=FStar.Math.Exp.fsti(36,12-36,48); use=FStar.Math.Exp.fst(62,4-62,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_94a7b25c06e6ec376d6871f4b78222bd))
  :named refinement_kinding_Tm_refine_94a7b25c06e6ec376d6871f4b78222bd))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.Math.Exp.fsti(41,4-42,33); use=FStar.Math.Exp.fsti(41,4-41,9)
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


; Encoding query formula : forall (x: FStar.Real.real)
;   (y: FStar.Real.real{x >. 0.0R /\ y >. 0.0R})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (x >. 0.0R /\ y >. 0.0R ==> ~(y == 0.0R)) /\
;   (forall (any_result: y: FStar.Real.real{x >. 0.0R /\ y >. 0.0R}).
;       y == any_result ==>
;       (forall (any_result: FStar.Real.real).
;           x /. y == any_result ==>
;           x /. y >. 0.0R /\
;           (forall (return_val: x: FStar.Real.real{x >. 0.0R}).
;               return_val == x /. y ==>
;               x /. y == return_val ==>
;               (forall (any_result: FStar.Real.real).
;                   FStar.Math.Exp.log (x /. y) == any_result ==>
;                   x >. 0.0R /\
;                   (forall (any_result: FStar.Real.real).
;                       x == any_result ==>
;                       (forall (any_result: FStar.Real.real).
;                           FStar.Math.Exp.log x == any_result ==>
;                           x >. 0.0R /\ y >. 0.0R ==> y >. 0.0R))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Math.Exp.log_div’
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
   ;; def=FStar.Math.Exp.fsti(40,0-42,33); use=FStar.Math.Exp.fsti(40,0-42,33)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 FStar.Real.real)
       (HasType @x1 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0))
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fsti(41,19-41,49)
      (and
       (implies
        ;; def=FStar.Math.Exp.fsti(40,24-40,46); use=FStar.Math.Exp.fsti(41,29-41,30)
        (and
         ;; def=FStar.Math.Exp.fsti(40,24-40,33); use=FStar.Math.Exp.fsti(41,29-41,30)
         (Valid
          ;; def=FStar.Math.Exp.fsti(40,24-40,33); use=FStar.Math.Exp.fsti(41,29-41,30)
          (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0)))
         ;; def=FStar.Math.Exp.fsti(40,37-40,46); use=FStar.Math.Exp.fsti(41,29-41,30)
         (Valid
          ;; def=FStar.Math.Exp.fsti(40,37-40,46); use=FStar.Math.Exp.fsti(41,29-41,30)
          (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0))))
        ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fsti(41,29-41,30)
        (or
         label_1
         ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fsti(41,29-41,30)
         (not
          ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fsti(41,29-41,30)
          (= @x1 (BoxReal 0.0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fsti(41,19-41,49)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0))
           ;; def=FStar.Real.fsti(39,21-39,22); use=FStar.Math.Exp.fsti(41,19-41,49)
           (= @x1 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fsti(41,19-41,49)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 FStar.Real.real)
              ;; def=FStar.Math.Exp.fsti(9,8-41,31); use=FStar.Math.Exp.fsti(41,19-41,31)
              (= (FStar.Real.op_Slash_Dot @x0 @x1) @x4))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fsti(41,19-41,49)
             (and
              ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(41,23-41,31)
              (or
               label_2
               ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(41,23-41,31)
               (Valid
                ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(41,23-41,31)
                (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x0 @x1) (BoxReal 0.0))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Exp.fsti(41,19-41,49)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Tm_refine_588475a4f32aab63f8300c00cddd4868)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Exp.fsti(41,19-41,49)
                  (= @x5 (FStar.Real.op_Slash_Dot @x0 @x1))
                  ;; def=FStar.Math.Exp.fsti(9,9-41,31); use=FStar.Math.Exp.fsti(41,19-41,49)
                  (= (FStar.Real.op_Slash_Dot @x0 @x1) @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fsti(41,19-41,49)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 FStar.Real.real)
                     ;; def=Prims.fst(160,41-160,42); use=FStar.Math.Exp.fsti(41,19-41,49)
                     (= (FStar.Math.Exp.log (FStar.Real.op_Slash_Dot @x0 @x1)) @x6))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fsti(41,19-41,49)
                    (and
                     ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(41,39-41,40)
                     (or
                      label_3
                      ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(41,39-41,40)
                      (Valid
                       ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(41,39-41,40)
                       (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fsti(41,19-41,49)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 FStar.Real.real)
                         ;; def=FStar.Math.Exp.fsti(9,9-40,14); use=FStar.Math.Exp.fsti(41,19-41,49)
                         (= @x0 @x7))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fsti(41,19-41,49)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 FStar.Real.real)
                            ;; def=FStar.Math.Exp.fsti(41,19-41,49); use=FStar.Math.Exp.fsti(41,19-41,49)
                            (= (FStar.Math.Exp.log @x0) @x8)
                            ;; def=FStar.Math.Exp.fsti(40,24-40,33); use=FStar.Math.Exp.fsti(41,48-41,49)
                            (Valid
                             ;; def=FStar.Math.Exp.fsti(40,24-40,33); use=FStar.Math.Exp.fsti(41,48-41,49)
                             (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0)))
                            ;; def=FStar.Math.Exp.fsti(40,37-40,46); use=FStar.Math.Exp.fsti(41,48-41,49)
                            (Valid
                             ;; def=FStar.Math.Exp.fsti(40,37-40,46); use=FStar.Math.Exp.fsti(41,48-41,49)
                             (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0))))
                           ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(41,48-41,49)
                           (or
                            label_4
                            ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(41,48-41,49)
                            (Valid
                             ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fsti(41,48-41,49)
                             (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
                          :qid @query.6)))
                       :qid @query.5))))
                   :qid @query.4)))
                :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Math.Exp.log_div, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Math.Exp.exp_sub
;;; Fact-ids: Name FStar.Math.Exp.exp_sub; Namespace FStar.Math.Exp
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     ;; def=FStar.Math.Exp.fsti(33,19-33,49); use=FStar.Math.Exp.fst(54,4-54,11)
     (=
      (FStar.Math.Exp.exp (FStar.Real.op_Subtraction_Dot @x0 @x1))
      (FStar.Real.op_Slash_Dot (FStar.Math.Exp.exp @x0) (FStar.Math.Exp.exp @x1))))
    :pattern ((FStar.Math.Exp.exp (FStar.Real.op_Subtraction_Dot @x0 @x1)))
    :qid lemma_FStar.Math.Exp.exp_sub))
  :named lemma_FStar.Math.Exp.exp_sub))
; Lemma: FStar.Math.Exp.log_mul
;;; Fact-ids: Name FStar.Math.Exp.log_mul; Namespace FStar.Math.Exp
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Real.real)
      (HasType @x1 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0)))
     ;; def=FStar.Math.Exp.fsti(37,19-37,49); use=FStar.Math.Exp.fst(62,4-62,11)
     (=
      (FStar.Math.Exp.log (FStar.Real.op_Star_Dot @x0 @x1))
      (FStar.Real.op_Plus_Dot (FStar.Math.Exp.log @x0) (FStar.Math.Exp.log @x1))))
    :pattern ((FStar.Math.Exp.log (FStar.Real.op_Star_Dot @x0 @x1)))
    :qid lemma_FStar.Math.Exp.log_mul))
  :named lemma_FStar.Math.Exp.log_mul))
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

(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Exp.fst(69,4-70,33); use=FStar.Math.Exp.fst(71,4-73,6)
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







; Encoding query formula : forall (x: FStar.Real.real) (y: FStar.Real.real{x >. 0.0R /\ y >. 0.0R}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (x >. 0.0R /\ y >. 0.0R ==> ~(y == 0.0R)) /\
;       (forall (any_result: y: FStar.Real.real{x >. 0.0R /\ y >. 0.0R}).
;           y == any_result ==>
;           (forall (any_result: FStar.Real.real).
;               x /. y == any_result ==>
;               x /. y >. 0.0R /\
;               (forall (return_val: x: FStar.Real.real{x >. 0.0R}).
;                   return_val == x /. y ==>
;                   x /. y == return_val ==>
;                   (forall (any_result: FStar.Real.real).
;                       FStar.Math.Exp.log (x /. y) == any_result ==>
;                       x >. 0.0R /\
;                       (forall (any_result: FStar.Real.real).
;                           x == any_result ==>
;                           (forall (any_result: FStar.Real.real).
;                               FStar.Math.Exp.log x == any_result ==>
;                               x >. 0.0R /\ y >. 0.0R ==> y >. 0.0R))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Math.Exp.log (x /. y) == FStar.Math.Exp.log x -. FStar.Math.Exp.log y ==>
;           p pure_result) ==>
;       (x >. 0.0R /\ y >. 0.0R ==> ~(y == 0.0R)) /\
;       (forall (any_result: y: FStar.Real.real{x >. 0.0R /\ y >. 0.0R}).
;           y == any_result ==>
;           (forall (any_result: FStar.Real.real).
;               1.0R /. y == any_result ==>
;               x >. 0.0R /\ 1.0R /. y >. 0.0R /\
;               (forall (return_val: y: FStar.Real.real{x >. 0.0R /\ y >. 0.0R}).
;                   return_val == 1.0R /. y ==>
;                   1.0R /. y == return_val ==>
;                   (forall (pure_result: Prims.unit).
;                       FStar.Math.Exp.log (x *. (1.0R /. y)) ==
;                       FStar.Math.Exp.log x +. FStar.Math.Exp.log (1.0R /. y) ==>
;                       x >. 0.0R /\
;                       (forall (any_result: FStar.Real.real).
;                           x == any_result ==>
;                           (forall (any_result: FStar.Real.real).
;                               FStar.Math.Exp.log x == any_result ==>
;                               (x >. 0.0R /\ y >. 0.0R ==> y >. 0.0R) /\
;                               (forall (any_result: y: FStar.Real.real{x >. 0.0R /\ y >. 0.0R}).
;                                   y == any_result ==>
;                                   (forall (any_result: FStar.Real.real).
;                                       FStar.Math.Exp.log y == any_result ==>
;                                       (forall (any_result: FStar.Real.real).
;                                           FStar.Math.Exp.log x -. FStar.Math.Exp.log y == any_result ==>
;                                           (forall (any_result: FStar.Real.real).
;                                               FStar.Math.Exp.exp (FStar.Math.Exp.log x -.
;                                                   FStar.Math.Exp.log y) ==
;                                               any_result ==>
;                                               x >. 0.0R /\
;                                               (forall (any_result: FStar.Real.real).
;                                                   x == any_result ==>
;                                                   (forall (any_result: FStar.Real.real).
;                                                       FStar.Math.Exp.log x == any_result ==>
;                                                       (forall (any_result: FStar.Real.real).
;                                                           FStar.Math.Exp.exp (FStar.Math.Exp.log x) ==
;                                                           any_result ==>
;                                                           (x >. 0.0R /\ y >. 0.0R ==> y >. 0.0R) /\
;                                                           (forall (any_result:
;                                                               y:
;                                                               FStar.Real.real
;                                                                 {x >. 0.0R /\ y >. 0.0R}).
;                                                               y == any_result ==>
;                                                               (forall (any_result: FStar.Real.real).
;                                                                   FStar.Math.Exp.log y == any_result ==>
;                                                                   (forall (any_result:
;                                                                       FStar.Real.real).
;                                                                       FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                             y) ==
;                                                                       any_result ==>
;                                                                       ~(FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                               y) ==
;                                                                         0.0R) /\
;                                                                       (forall (return_val:
;                                                                           d:
;                                                                           FStar.Real.real
;                                                                             {~(d == 0.0R)}).
;                                                                           return_val ==
;                                                                           FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                                 y) ==>
;                                                                           FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                                 y) ==
;                                                                           return_val ==>
;                                                                           (forall (any_result:
;                                                                               FStar.Real.real).
;                                                                               FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                                     x) /.
;                                                                               FStar.Math.Exp.exp (FStar.Math.Exp.log
;                                                                                     y) ==
;                                                                               any_result ==>
;                                                                               (forall (any_result:
;                                                                                   Prims.prop).
;                                                                                   FStar.Math.Exp.exp
;                                                                                     (FStar.Math.Exp.log
;                                                                                         x -.
;                                                                                       FStar.Math.Exp.log
;                                                                                         y) ==
;                                                                                   FStar.Math.Exp.exp
;                                                                                     (FStar.Math.Exp.log
;                                                                                         x) /.
;                                                                                   FStar.Math.Exp.exp
;                                                                                     (FStar.Math.Exp.log
;                                                                                         y) ==
;                                                                                   any_result ==>
;                                                                                   FStar.Math.Exp.exp
;                                                                                     (FStar.Math.Exp.log
;                                                                                         x -.
;                                                                                       FStar.Math.Exp.log
;                                                                                         y) ==
;                                                                                   FStar.Math.Exp.exp
;                                                                                     (FStar.Math.Exp.log
;                                                                                         x) /.
;                                                                                   FStar.Math.Exp.exp
;                                                                                     (FStar.Math.Exp.log
;                                                                                         y) /\
;                                                                                   (forall (pure_result:
;                                                                                       Prims.unit).
;                                                                                       FStar.Math.Exp.exp
;                                                                                         (FStar.Math.Exp.log
;                                                                                             x -.
;                                                                                           FStar.Math.Exp.log
;                                                                                             y) ==
;                                                                                       FStar.Math.Exp.exp
;                                                                                         (FStar.Math.Exp.log
;                                                                                             x) /.
;                                                                                       FStar.Math.Exp.exp
;                                                                                         (FStar.Math.Exp.log
;                                                                                             y) ==>
;                                                                                       (forall (any_result:
;                                                                                           Prims.unit)
;                                                                                         .
;                                                                                           p any_result
;                                                                                           ))))))))))
;                                               ))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let log_div’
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
       (HasType @x0 FStar.Real.real)
       (HasType @x1 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Math.Exp.fst(71,4-73,6); use=FStar.Math.Exp.fst(71,4-73,6)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(71,4-73,6)
          (and
           (implies
            ;; def=FStar.Math.Exp.fst(68,24-68,46); use=FStar.Math.Exp.fst(71,4-73,6)
            (and
             ;; def=FStar.Math.Exp.fst(68,24-68,33); use=FStar.Math.Exp.fst(71,4-73,6)
             (Valid
              ;; def=FStar.Math.Exp.fst(68,24-68,33); use=FStar.Math.Exp.fst(71,4-73,6)
              (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0)))
             ;; def=FStar.Math.Exp.fst(68,37-68,46); use=FStar.Math.Exp.fst(71,4-73,6)
             (Valid
              ;; def=FStar.Math.Exp.fst(68,37-68,46); use=FStar.Math.Exp.fst(71,4-73,6)
              (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0))))
            ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fst(69,29-69,30)
            (or
             label_1
             ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fst(71,4-73,6)
             (not
              ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fst(71,4-73,6)
              (= @x1 (BoxReal 0.0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0))
               ;; def=FStar.Real.fsti(39,21-39,22); use=FStar.Math.Exp.fst(71,4-73,6)
               (= @x1 @x3))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 FStar.Real.real)
                  ;; def=FStar.Math.Exp.fsti(9,8-9,27); use=FStar.Math.Exp.fst(71,4-73,6)
                  (= (FStar.Real.op_Slash_Dot @x0 @x1) @x4))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(71,4-73,6)
                 (and
                  ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(69,23-69,31)
                  (or
                   label_2
                   ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(71,4-73,6)
                   (Valid
                    ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(71,4-73,6)
                    (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x0 @x1) (BoxReal 0.0))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Exp.fst(71,4-73,6)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 Tm_refine_588475a4f32aab63f8300c00cddd4868)
                      ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Exp.fst(71,4-73,6)
                      (= @x5 (FStar.Real.op_Slash_Dot @x0 @x1))
                      ;; def=FStar.Math.Exp.fsti(9,9-9,10); use=FStar.Math.Exp.fst(71,4-73,6)
                      (= (FStar.Real.op_Slash_Dot @x0 @x1) @x5))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 FStar.Real.real)
                         ;; def=Prims.fst(160,41-160,42); use=FStar.Math.Exp.fst(71,4-73,6)
                         (= (FStar.Math.Exp.log (FStar.Real.op_Slash_Dot @x0 @x1)) @x6))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(71,4-73,6)
                        (and
                         ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(69,39-69,40)
                         (or
                          label_3
                          ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(71,4-73,6)
                          (Valid
                           ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(71,4-73,6)
                           (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                         (forall ((@x7 Term))
                          (! (implies
                            (and
                             (HasType @x7 FStar.Real.real)
                             ;; def=FStar.Math.Exp.fsti(9,9-9,10); use=FStar.Math.Exp.fst(71,4-73,6)
                             (= @x0 @x7))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType @x8 FStar.Real.real)
                                ;; def=FStar.Math.Exp.fst(69,19-69,49); use=FStar.Math.Exp.fst(71,4-73,6)
                                (= (FStar.Math.Exp.log @x0) @x8)
                                ;; def=FStar.Math.Exp.fst(68,24-68,33); use=FStar.Math.Exp.fst(71,4-73,6)
                                (Valid
                                 ;; def=FStar.Math.Exp.fst(68,24-68,33); use=FStar.Math.Exp.fst(71,4-73,6)
                                 (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0)))
                                ;; def=FStar.Math.Exp.fst(68,37-68,46); use=FStar.Math.Exp.fst(71,4-73,6)
                                (Valid
                                 ;; def=FStar.Math.Exp.fst(68,37-68,46); use=FStar.Math.Exp.fst(71,4-73,6)
                                 (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0))))
                               ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(69,48-69,49)
                               (or
                                label_4
                                ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(71,4-73,6)
                                (Valid
                                 ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(71,4-73,6)
                                 (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
                              :qid @query.7)))
                           :qid @query.6))))
                       :qid @query.5)))
                    :qid @query.4))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(71,4-73,6)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_5 (HasType @x3 Prims.unit))
               ;; def=FStar.Math.Exp.fst(69,19-69,49); use=FStar.Math.Exp.fst(71,4-73,6)
               (or
                label_6
                ;; def=FStar.Math.Exp.fst(69,19-69,49); use=FStar.Math.Exp.fst(71,4-73,6)
                (=
                 (FStar.Math.Exp.log (FStar.Real.op_Slash_Dot @x0 @x1))
                 (FStar.Real.op_Subtraction_Dot (FStar.Math.Exp.log @x0) (FStar.Math.Exp.log @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(71,4-73,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(71,4-73,6)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(71,4-73,6)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Exp.fst(71,4-73,6)
                (ApplyTT @x2 @x3)))
             :qid @query.9)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(71,4-73,6)
          (and
           (implies
            ;; def=FStar.Math.Exp.fst(68,24-68,46); use=FStar.Math.Exp.fst(71,23-71,24)
            (and
             ;; def=FStar.Math.Exp.fst(68,24-68,33); use=FStar.Math.Exp.fst(71,23-71,24)
             (Valid
              ;; def=FStar.Math.Exp.fst(68,24-68,33); use=FStar.Math.Exp.fst(71,23-71,24)
              (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0)))
             ;; def=FStar.Math.Exp.fst(68,37-68,46); use=FStar.Math.Exp.fst(71,23-71,24)
             (Valid
              ;; def=FStar.Math.Exp.fst(68,37-68,46); use=FStar.Math.Exp.fst(71,23-71,24)
              (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0))))
            ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fst(71,23-71,24)
            (or
             label_7
             ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fst(71,23-71,24)
             (not
              ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fst(71,23-71,24)
              (= @x1 (BoxReal 0.0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0))
               ;; def=FStar.Real.fsti(39,21-39,22); use=FStar.Math.Exp.fst(71,4-73,6)
               (= @x1 @x3))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 FStar.Real.real)
                  ;; def=FStar.Math.Exp.fsti(36,12-36,48); use=FStar.Math.Exp.fst(71,4-71,25)
                  (= (FStar.Real.op_Slash_Dot (BoxReal 1.0) @x1) @x4))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(71,4-73,6)
                 (and
                  ;; def=FStar.Math.Exp.fsti(36,24-36,33); use=FStar.Math.Exp.fst(71,14-71,25)
                  (or
                   label_8
                   ;; def=FStar.Math.Exp.fsti(36,24-36,33); use=FStar.Math.Exp.fst(71,14-71,25)
                   (Valid
                    ;; def=FStar.Math.Exp.fsti(36,24-36,33); use=FStar.Math.Exp.fst(71,14-71,25)
                    (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0))))
                  ;; def=FStar.Math.Exp.fsti(36,37-36,46); use=FStar.Math.Exp.fst(71,14-71,25)
                  (or
                   label_9
                   ;; def=FStar.Math.Exp.fsti(36,37-36,46); use=FStar.Math.Exp.fst(71,14-71,25)
                   (Valid
                    ;; def=FStar.Math.Exp.fsti(36,37-36,46); use=FStar.Math.Exp.fst(71,14-71,25)
                    (FStar.Real.op_Greater_Dot
                     (FStar.Real.op_Slash_Dot (BoxReal 1.0) @x1)
                     (BoxReal 0.0))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Exp.fst(71,4-73,6)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Exp.fst(71,4-73,6)
                      (= @x5 (FStar.Real.op_Slash_Dot (BoxReal 1.0) @x1))
                      ;; def=FStar.Math.Exp.fsti(36,15-36,16); use=FStar.Math.Exp.fst(71,4-73,6)
                      (= (FStar.Real.op_Slash_Dot (BoxReal 1.0) @x1) @x5))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(71,4-71,11)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.unit)
                         ;; def=FStar.Math.Exp.fsti(37,19-37,49); use=FStar.Math.Exp.fst(71,4-71,11)
                         (=
                          (FStar.Math.Exp.log
                           (FStar.Real.op_Star_Dot @x0 (FStar.Real.op_Slash_Dot (BoxReal 1.0) @x1)))
                          (FStar.Real.op_Plus_Dot
                           (FStar.Math.Exp.log @x0)
                           (FStar.Math.Exp.log (FStar.Real.op_Slash_Dot (BoxReal 1.0) @x1)))))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(71,4-73,6)
                        (and
                         ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(72,21-72,22)
                         (or
                          label_10
                          ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(72,21-72,22)
                          (Valid
                           ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(72,21-72,22)
                           (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                         (forall ((@x7 Term))
                          (! (implies
                            (and
                             (HasType @x7 FStar.Real.real)
                             ;; def=FStar.Math.Exp.fsti(9,9-9,10); use=FStar.Math.Exp.fst(71,4-73,6)
                             (= @x0 @x7))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType @x8 FStar.Real.real)
                                ;; def=FStar.Math.Exp.fst(71,4-73,6); use=FStar.Math.Exp.fst(71,4-73,6)
                                (= (FStar.Math.Exp.log @x0) @x8))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(71,4-73,6)
                               (and
                                (implies
                                 ;; def=FStar.Math.Exp.fst(68,24-68,46); use=FStar.Math.Exp.fst(72,30-72,31)
                                 (and
                                  ;; def=FStar.Math.Exp.fst(68,24-68,33); use=FStar.Math.Exp.fst(72,30-72,31)
                                  (Valid
                                   ;; def=FStar.Math.Exp.fst(68,24-68,33); use=FStar.Math.Exp.fst(72,30-72,31)
                                   (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0)))
                                  ;; def=FStar.Math.Exp.fst(68,37-68,46); use=FStar.Math.Exp.fst(72,30-72,31)
                                  (Valid
                                   ;; def=FStar.Math.Exp.fst(68,37-68,46); use=FStar.Math.Exp.fst(72,30-72,31)
                                   (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0))))
                                 ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(72,30-72,31)
                                 (or
                                  label_11
                                  ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(72,30-72,31)
                                  (Valid
                                   ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(72,30-72,31)
                                   (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                (forall ((@x9 Term))
                                 (! (implies
                                   (and
                                    (HasType @x9 (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd @x0))
                                    ;; def=FStar.Math.Exp.fsti(9,9-9,10); use=FStar.Math.Exp.fst(71,4-73,6)
                                    (= @x1 @x9))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                   (forall ((@x10 Term))
                                    (! (implies
                                      (and
                                       (HasType @x10 FStar.Real.real)
                                       ;; def=FStar.Math.Exp.fst(71,4-73,6); use=FStar.Math.Exp.fst(71,4-73,6)
                                       (= (FStar.Math.Exp.log @x1) @x10))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                      (forall ((@x11 Term))
                                       (! (implies
                                         (and
                                          (HasType @x11 FStar.Real.real)
                                          ;; def=FStar.Math.Exp.fsti(6,9-6,10); use=FStar.Math.Exp.fst(71,4-73,6)
                                          (=
                                           (FStar.Real.op_Subtraction_Dot
                                            (FStar.Math.Exp.log @x0)
                                            (FStar.Math.Exp.log @x1))
                                           @x11))
                                         ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                         (forall ((@x12 Term))
                                          (! (implies
                                            (and
                                             (HasType @x12 FStar.Real.real)
                                             ;; def=Prims.fst(160,41-160,42); use=FStar.Math.Exp.fst(71,4-73,6)
                                             (=
                                              (FStar.Math.Exp.exp
                                               (FStar.Real.op_Subtraction_Dot
                                                (FStar.Math.Exp.log @x0)
                                                (FStar.Math.Exp.log @x1)))
                                              @x12))
                                            ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(71,4-73,6)
                                            (and
                                             ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(72,45-72,46)
                                             (or
                                              label_12
                                              ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(72,45-72,46)
                                              (Valid
                                               ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(72,45-72,46)
                                               (FStar.Real.op_Greater_Dot @x0 (BoxReal 0.0))))
                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                             (forall ((@x13 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x13 FStar.Real.real)
                                                 ;; def=FStar.Math.Exp.fsti(9,9-9,10); use=FStar.Math.Exp.fst(71,4-73,6)
                                                 (= @x0 @x13))
                                                ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                                (forall ((@x14 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x14 FStar.Real.real)
                                                    ;; def=FStar.Math.Exp.fsti(6,9-6,10); use=FStar.Math.Exp.fst(71,4-73,6)
                                                    (= (FStar.Math.Exp.log @x0) @x14))
                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                                   (forall ((@x15 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x15 FStar.Real.real)
                                                       ;; def=FStar.Math.Exp.fst(71,4-73,6); use=FStar.Math.Exp.fst(71,4-73,6)
                                                       (=
                                                        (FStar.Math.Exp.exp (FStar.Math.Exp.log @x0))
                                                        @x15))
                                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(71,4-73,6)
                                                      (and
                                                       (implies
                                                        ;; def=FStar.Math.Exp.fst(68,24-68,46); use=FStar.Math.Exp.fst(72,60-72,61)
                                                        (and
                                                         ;; def=FStar.Math.Exp.fst(68,24-68,33); use=FStar.Math.Exp.fst(72,60-72,61)
                                                         (Valid
                                                          ;; def=FStar.Math.Exp.fst(68,24-68,33); use=FStar.Math.Exp.fst(72,60-72,61)
                                                          (FStar.Real.op_Greater_Dot
                                                           @x0
                                                           (BoxReal 0.0)))
                                                         ;; def=FStar.Math.Exp.fst(68,37-68,46); use=FStar.Math.Exp.fst(72,60-72,61)
                                                         (Valid
                                                          ;; def=FStar.Math.Exp.fst(68,37-68,46); use=FStar.Math.Exp.fst(72,60-72,61)
                                                          (FStar.Real.op_Greater_Dot
                                                           @x1
                                                           (BoxReal 0.0))))
                                                        ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(72,60-72,61)
                                                        (or
                                                         label_13
                                                         ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(72,60-72,61)
                                                         (Valid
                                                          ;; def=FStar.Math.Exp.fsti(9,16-9,25); use=FStar.Math.Exp.fst(72,60-72,61)
                                                          (FStar.Real.op_Greater_Dot
                                                           @x1
                                                           (BoxReal 0.0)))))
                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                                       (forall ((@x16 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType
                                                            @x16
                                                            (Tm_refine_94a7b25c06e6ec376d6871f4b78222bd
                                                             @x0))
                                                           ;; def=FStar.Math.Exp.fsti(9,9-9,10); use=FStar.Math.Exp.fst(71,4-73,6)
                                                           (= @x1 @x16))
                                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                                          (forall ((@x17 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x17 FStar.Real.real)
                                                              ;; def=FStar.Math.Exp.fsti(6,9-6,10); use=FStar.Math.Exp.fst(71,4-73,6)
                                                              (= (FStar.Math.Exp.log @x1) @x17))
                                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                                             (forall ((@x18 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType @x18 FStar.Real.real)
                                                                 ;; def=FStar.Real.fsti(39,21-39,39); use=FStar.Math.Exp.fst(72,48-72,62)
                                                                 (=
                                                                  (FStar.Math.Exp.exp
                                                                   (FStar.Math.Exp.log @x1))
                                                                  @x18))
                                                                ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Exp.fst(71,4-73,6)
                                                                (and
                                                                 ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fst(72,51-72,62)
                                                                 (or
                                                                  label_14
                                                                  ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fst(72,51-72,62)
                                                                  (not
                                                                   ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Math.Exp.fst(72,51-72,62)
                                                                   (=
                                                                    (FStar.Math.Exp.exp
                                                                     (FStar.Math.Exp.log @x1))
                                                                    (BoxReal 0.0))))
                                                                 ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Exp.fst(71,4-73,6)
                                                                 (forall ((@x19 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType
                                                                      @x19
                                                                      Tm_refine_9e0f88e4acb351412af94f4da769e2c3)
                                                                     ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Exp.fst(71,4-73,6)
                                                                     (=
                                                                      @x19
                                                                      (FStar.Math.Exp.exp
                                                                       (FStar.Math.Exp.log @x1)))
                                                                     ;; def=FStar.Real.fsti(39,21-39,22); use=FStar.Math.Exp.fst(71,4-73,6)
                                                                     (=
                                                                      (FStar.Math.Exp.exp
                                                                       (FStar.Math.Exp.log @x1))
                                                                      @x19))
                                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                                                    (forall ((@x20 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType
                                                                         @x20
                                                                         FStar.Real.real)
                                                                        ;; def=Prims.fst(160,48-160,49); use=FStar.Math.Exp.fst(71,4-73,6)
                                                                        (=
                                                                         (FStar.Real.op_Slash_Dot
                                                                          (FStar.Math.Exp.exp
                                                                           (FStar.Math.Exp.log @x0))
                                                                          (FStar.Math.Exp.exp
                                                                           (FStar.Math.Exp.log @x1)))
                                                                         @x20))
                                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                                                       (forall ((@x21 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType @x21 Prims.prop)
                                                                           ;; def=Prims.fst(620,13-620,14); use=FStar.Math.Exp.fst(71,4-73,6)
                                                                           (=
                                                                            (Prims.eq2
                                                                             U_zero
                                                                             FStar.Real.real
                                                                             (FStar.Math.Exp.exp
                                                                              (FStar.Real.op_Subtraction_Dot
                                                                               (FStar.Math.Exp.log
                                                                                @x0)
                                                                               (FStar.Math.Exp.log
                                                                                @x1)))
                                                                             (FStar.Real.op_Slash_Dot
                                                                              (FStar.Math.Exp.exp
                                                                               (FStar.Math.Exp.log
                                                                                @x0))
                                                                              (FStar.Math.Exp.exp
                                                                               (FStar.Math.Exp.log
                                                                                @x1))))
                                                                            @x21))
                                                                          ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Exp.fst(72,4-72,10)
                                                                          (and
                                                                           ;; def=FStar.Math.Exp.fst(72,11-72,63); use=FStar.Math.Exp.fst(72,4-72,10)
                                                                           (or
                                                                            label_15
                                                                            ;; def=FStar.Math.Exp.fst(72,11-72,63); use=FStar.Math.Exp.fst(72,4-72,10)
                                                                            (=
                                                                             (FStar.Math.Exp.exp
                                                                              (FStar.Real.op_Subtraction_Dot
                                                                               (FStar.Math.Exp.log
                                                                                @x0)
                                                                               (FStar.Math.Exp.log
                                                                                @x1)))
                                                                             (FStar.Real.op_Slash_Dot
                                                                              (FStar.Math.Exp.exp
                                                                               (FStar.Math.Exp.log
                                                                                @x0))
                                                                              (FStar.Math.Exp.exp
                                                                               (FStar.Math.Exp.log
                                                                                @x1)))))
                                                                           ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Exp.fst(72,4-72,10)
                                                                           (forall ((@x22 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x22
                                                                                Prims.unit)
                                                                               ;; def=FStar.Math.Exp.fst(72,11-72,63); use=FStar.Math.Exp.fst(72,4-72,10)
                                                                               (=
                                                                                (FStar.Math.Exp.exp
                                                                                 (FStar.Real.op_Subtraction_Dot
                                                                                  (FStar.Math.Exp.log
                                                                                   @x0)
                                                                                  (FStar.Math.Exp.log
                                                                                   @x1)))
                                                                                (FStar.Real.op_Slash_Dot
                                                                                 (FStar.Math.Exp.exp
                                                                                  (FStar.Math.Exp.log
                                                                                   @x0))
                                                                                 (FStar.Math.Exp.exp
                                                                                  (FStar.Math.Exp.log
                                                                                   @x1)))))
                                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                                                              (forall ((@x23 Term))
                                                                               (! (implies
                                                                                 (HasType
                                                                                  @x23
                                                                                  Prims.unit)
                                                                                 ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                                                                 (Valid
                                                                                  ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Exp.fst(71,4-73,6)
                                                                                  (ApplyTT @x2 @x23)))
                                                                                :qid @query.30)))
                                                                             :qid @query.29))))
                                                                         :qid @query.28)))
                                                                      :qid @query.27)))
                                                                   :qid @query.26))))
                                                               :qid @query.25)))
                                                            :qid @query.24)))
                                                         :qid @query.23))))
                                                     :qid @query.22)))
                                                  :qid @query.21)))
                                               :qid @query.20))))
                                           :qid @query.19)))
                                        :qid @query.18)))
                                     :qid @query.17)))
                                  :qid @query.16))))
                              :qid @query.15)))
                           :qid @query.14))))
                       :qid @query.13)))
                    :qid @query.12))))
                :qid @query.11)))
             :qid @query.10))))
         :qid @query.8))))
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

; QUERY ID: (FStar.Math.Exp.log_div, 2)
; STATUS: unsat
