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

(declare-fun FStar.IndefiniteDescription.indefinite_description_ghost (Universe Term Term) Term)
(declare-fun Prims.prop () Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_6f7ed314c16302398e68803a14017f08 (Universe Term) Term)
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
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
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
; free var typing
;;; Fact-ids: Name FStar.IndefiniteDescription.indefinite_description_ghost; Namespace FStar.IndefiniteDescription
(assert
 (! ;; def=FStar.IndefiniteDescription.fst(27,4-27,32); use=FStar.IndefiniteDescription.fst(27,4-27,32)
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
(push) ;; push{1
; universe local constant
(declare-fun uu___33 () Universe)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type) (p: (_: a -> Prims.prop){exists (x: a). p x}).
;   (* - Could not prove post-condition *)
;   p (FStar.IndefiniteDescription.indefinite_description_ghost a p)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let indefinite_description_tot’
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
       (HasType @x0 (Tm_type uu___33))
       (HasType @x1 (Tm_refine_6f7ed314c16302398e68803a14017f08 uu___33 @x0)))
      ;; def=FStar.IndefiniteDescription.fst(33,27-33,30); use=FStar.IndefiniteDescription.fst(34,4-34,49)
      (or
       label_1
       ;; def=FStar.IndefiniteDescription.fst(33,27-33,30); use=FStar.IndefiniteDescription.fst(34,4-34,49)
       (Valid
        ;; def=FStar.IndefiniteDescription.fst(33,27-33,30); use=FStar.IndefiniteDescription.fst(34,4-34,49)
        (ApplyTT @x1 (FStar.IndefiniteDescription.indefinite_description_ghost uu___33 @x0 @x1)))))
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

; QUERY ID: (FStar.IndefiniteDescription.indefinite_description_tot, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Tm_refine_0a072959e7be7be61159772bf968ea07 (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
  :named refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop).
;   (* - Could not prove post-condition *)
;   forall (any_result: b: Prims.bool{b <==> p}). (any_result <==> p) ==> (any_result = true <==> p)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let strong_excluded_middle’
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
      (HasType @x0 Prims.prop)
      ;; def=Prims.fst(419,66-419,102); use=FStar.IndefiniteDescription.fst(40,2-40,3)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0))
          ;; def=Prims.fst(636,47-636,55); use=FStar.IndefiniteDescription.fst(40,2-40,3)
          (iff
           ;; def=Prims.fst(636,38-636,39); use=FStar.IndefiniteDescription.fst(40,2-40,3)
           (BoxBool_proj_0 @x1)
           ;; def=FStar.IndefiniteDescription.fst(39,28-39,29); use=FStar.IndefiniteDescription.fst(40,2-40,3)
           (Valid
            ;; def=FStar.IndefiniteDescription.fst(39,28-39,29); use=FStar.IndefiniteDescription.fst(40,2-40,3)
            @x0)))
         ;; def=FStar.IndefiniteDescription.fst(39,53-39,68); use=FStar.IndefiniteDescription.fst(40,2-40,3)
         (or
          label_1
          ;; def=FStar.IndefiniteDescription.fst(39,53-39,68); use=FStar.IndefiniteDescription.fst(40,2-40,3)
          (iff
           ;; def=FStar.IndefiniteDescription.fst(39,53-39,61); use=FStar.IndefiniteDescription.fst(40,2-40,3)
           (= @x1 (BoxBool true))
           ;; def=FStar.IndefiniteDescription.fst(39,28-39,29); use=FStar.IndefiniteDescription.fst(39,67-39,68)
           (Valid
            ;; def=FStar.IndefiniteDescription.fst(39,28-39,29); use=FStar.IndefiniteDescription.fst(39,67-39,68)
            @x0))))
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

; QUERY ID: (FStar.IndefiniteDescription.strong_excluded_middle, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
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
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: nat -> Prims.GTot bool
(declare-fun Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3 () Term)
; kinding_Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3
;;; Fact-ids: 
(assert
 (! (HasType Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3 (Tm_type U_zero))
  :named kinding_Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fst(48,36-48,52); use=FStar.IndefiniteDescription.fst(48,36-48,52)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3))
    :qid FStar.IndefiniteDescription_pre_typing_Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3))
  :named FStar.IndefiniteDescription_pre_typing_Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3))
; interpretation_Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fst(48,36-48,52); use=FStar.IndefiniteDescription.fst(48,36-48,52)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3)
     ;; def=FStar.IndefiniteDescription.fst(48,36-48,52); use=FStar.IndefiniteDescription.fst(48,36-48,52)
     (forall ((@x1 Term))
      (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Prims.bool))
       :pattern ((ApplyTT @x0 @x1))
       :qid
        FStar.IndefiniteDescription_interpretation_Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3.1)))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3))
    :qid FStar.IndefiniteDescription_interpretation_Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3))
  :named FStar.IndefiniteDescription_interpretation_Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3))
; _: nat -> prop
(declare-fun Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 () Term)
; kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 (Tm_type U_zero))
  :named kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fst(48,36-48,39); use=FStar.IndefiniteDescription.fst(50,4-50,55)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
    :qid FStar.IndefiniteDescription_pre_typing_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
  :named FStar.IndefiniteDescription_pre_typing_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
; interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fst(48,36-48,39); use=FStar.IndefiniteDescription.fst(50,4-50,55)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
     (and
      ;; def=FStar.IndefiniteDescription.fst(48,36-48,39); use=FStar.IndefiniteDescription.fst(50,4-50,55)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.IndefiniteDescription_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
    :qid FStar.IndefiniteDescription_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
  :named FStar.IndefiniteDescription_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
(declare-fun Tm_refine_93786f67922293ca531e1fb34c3638ac () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_93786f67922293ca531e1fb34c3638ac (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_93786f67922293ca531e1fb34c3638ac))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,43-29,77); use=FStar.IndefiniteDescription.fst(50,4-50,55)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_93786f67922293ca531e1fb34c3638ac)
     (and
      (HasTypeFuel @u0 @x1 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
      ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=FStar.IndefiniteDescription.fst(50,4-50,55)
      (exists ((@x2 Term))
       (! (and
         (HasType @x2 Prims.nat)
         ;; def=FStar.IndefiniteDescription.fsti(29,71-29,74); use=FStar.IndefiniteDescription.fst(50,4-50,55)
         (Valid
          ;; def=FStar.IndefiniteDescription.fsti(29,71-29,74); use=FStar.IndefiniteDescription.fst(50,4-50,55)
          (ApplyTT @x1 @x2)))
        :qid refinement_interpretation_Tm_refine_93786f67922293ca531e1fb34c3638ac.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_93786f67922293ca531e1fb34c3638ac))
    :qid refinement_interpretation_Tm_refine_93786f67922293ca531e1fb34c3638ac))
  :named refinement_interpretation_Tm_refine_93786f67922293ca531e1fb34c3638ac))
; haseq for Tm_refine_93786f67922293ca531e1fb34c3638ac
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_93786f67922293ca531e1fb34c3638ac))
   (Valid (Prims.hasEq U_zero Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)))
  :named haseqTm_refine_93786f67922293ca531e1fb34c3638ac))
(declare-fun Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=FStar.IndefiniteDescription.fst(50,4-50,55)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f))
  :named refinement_kinding_Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=FStar.IndefiniteDescription.fst(50,4-50,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.IndefiniteDescription.fst(50,45-50,54); use=FStar.IndefiniteDescription.fst(50,4-50,55)
      (= (ApplyTT @x2 @x1) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f @x2)))
    :qid refinement_interpretation_Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f))
  :named refinement_interpretation_Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f))
; haseq for Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=FStar.IndefiniteDescription.fst(50,4-50,55)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f @x0))))
    :qid haseqTm_refine_f3db4b290bcde56fe0046b79b9c3a13f))
  :named haseqTm_refine_f3db4b290bcde56fe0046b79b9c3a13f))


(declare-fun Tm_abs_774afb06e2b98544b58dfff786279c1d (Term) Term)
; typing_Tm_abs_774afb06e2b98544b58dfff786279c1d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fst(50,45-50,54); use=FStar.IndefiniteDescription.fst(50,45-50,54)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_774afb06e2b98544b58dfff786279c1d @x0)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_774afb06e2b98544b58dfff786279c1d @x0))
    :qid typing_Tm_abs_774afb06e2b98544b58dfff786279c1d))
  :named typing_Tm_abs_774afb06e2b98544b58dfff786279c1d))
; interpretation_Tm_abs_774afb06e2b98544b58dfff786279c1d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fst(50,45-50,54); use=FStar.IndefiniteDescription.fst(50,45-50,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_774afb06e2b98544b58dfff786279c1d @x1) @x0)
     (Prims.eq2 U_zero Prims.bool (ApplyTT @x1 @x0) (BoxBool true)))
    :pattern ((ApplyTT (Tm_abs_774afb06e2b98544b58dfff786279c1d @x1) @x0))
    :qid interpretation_Tm_abs_774afb06e2b98544b58dfff786279c1d))
  :named interpretation_Tm_abs_774afb06e2b98544b58dfff786279c1d))


; Encoding query formula : forall (p: (_: Prims.nat -> Prims.GTot Prims.bool)).
;   (forall (p: Prims.pure_post Prims.nat).
;       ~(forall (n: Prims.nat). ~(p n)) /\
;       (forall (ghost_result: Prims.nat). p ghost_result ==> p ghost_result) ==>
;       (exists (x: Prims.nat). p x == true) /\
;       (forall (any_result: p: (_: Prims.nat -> Prims.prop){exists (x: Prims.nat). p x}).
;           (fun n -> p n == true) == any_result ==>
;           (forall (any_result: x: Prims.nat{p x == true}) (return_val: x: Prims.nat{p x == true}).
;               return_val == any_result ==> p return_val))) /\
;   (forall (p: Prims.pure_post Prims.nat).
;       ~(forall (n: Prims.nat). ~(p n)) /\
;       (forall (ghost_result: Prims.nat). p ghost_result ==> p ghost_result) ==>
;       ~(forall (n: Prims.nat). ~(p n)) /\
;       (forall (ghost_result: Prims.nat).
;           p ghost_result ==>
;           ghost_result ==
;           FStar.IndefiniteDescription.indefinite_description_ghost Prims.nat (fun n -> p n == true) ==>
;           (forall (return_val: Prims.nat). return_val == ghost_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let stronger_markovs_principle’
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
      (HasType @x0 Tm_ghost_arrow_eaf0e881316979a10a835f9aef894ea3)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.nat))
           ;; def=FStar.IndefiniteDescription.fst(49,26-49,54); use=FStar.IndefiniteDescription.fst(50,4-50,55)
           (not
            ;; def=FStar.IndefiniteDescription.fst(49,28-49,53); use=FStar.IndefiniteDescription.fst(50,4-50,55)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.nat)
               ;; def=FStar.IndefiniteDescription.fst(49,46-49,52); use=FStar.IndefiniteDescription.fst(50,4-50,55)
               (not
                ;; def=FStar.IndefiniteDescription.fst(49,47-49,52); use=FStar.IndefiniteDescription.fst(50,4-50,55)
                (BoxBool_proj_0 (ApplyTT @x0 @x2))))
              :qid @query.2)))
           ;; def=Prims.fst(453,36-453,100); use=FStar.IndefiniteDescription.fst(50,4-50,55)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_1 (HasType @x2 Prims.nat))
               ;; def=FStar.IndefiniteDescription.fst(49,75-49,78); use=FStar.IndefiniteDescription.fst(50,4-50,55)
               (or
                label_2
                ;; def=FStar.IndefiniteDescription.fst(49,75-49,78); use=FStar.IndefiniteDescription.fst(50,4-50,55)
                (BoxBool_proj_0 (ApplyTT @x0 @x2))))
              ;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(50,4-50,55)
              (Valid
               ;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(50,4-50,55)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(50,4-50,55)
               (Valid
                ;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(50,4-50,55)
                (ApplyTT @x1 @x2)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.IndefiniteDescription.fst(50,4-50,55)
          (and
           ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=FStar.IndefiniteDescription.fst(50,45-50,54)
           (or
            label_3
            ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=FStar.IndefiniteDescription.fst(50,45-50,54)
            (exists ((@x2 Term))
             (! (and
               (HasType @x2 Prims.nat)
               ;; def=FStar.IndefiniteDescription.fst(50,45-50,54); use=FStar.IndefiniteDescription.fst(50,45-50,54)
               (= (ApplyTT @x0 @x2) (BoxBool true)))
              :qid @query.4)))
           ;; def=Prims.fst(419,66-419,102); use=FStar.IndefiniteDescription.fst(50,4-50,55)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Tm_refine_93786f67922293ca531e1fb34c3638ac)
               ;; def=FStar.IndefiniteDescription.fsti(29,44-29,45); use=FStar.IndefiniteDescription.fst(50,4-50,55)
               (= (Tm_abs_774afb06e2b98544b58dfff786279c1d @x0) @x2))
              ;; def=Prims.fst(419,66-419,102); use=FStar.IndefiniteDescription.fst(50,4-50,55)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f @x0))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.IndefiniteDescription.fst(50,4-50,55)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (Tm_refine_f3db4b290bcde56fe0046b79b9c3a13f @x0))
                     ;; def=Prims.fst(322,26-322,41); use=FStar.IndefiniteDescription.fst(50,4-50,55)
                     (= @x4 @x3))
                    ;; def=Prims.fst(322,46-322,58); use=FStar.IndefiniteDescription.fst(50,4-50,55)
                    (Valid
                     ;; def=Prims.fst(322,46-322,58); use=FStar.IndefiniteDescription.fst(50,4-50,55)
                     (ApplyTT @x1 @x4)))
                   :qid @query.7)))
                :qid @query.6)))
             :qid @query.5))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.nat))
           ;; def=FStar.IndefiniteDescription.fsti(49,26-49,54); use=FStar.IndefiniteDescription.fst(50,4-50,55)
           (not
            ;; def=FStar.IndefiniteDescription.fsti(49,28-49,53); use=FStar.IndefiniteDescription.fst(50,4-50,55)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.nat)
               ;; def=FStar.IndefiniteDescription.fsti(49,46-49,52); use=FStar.IndefiniteDescription.fst(50,4-50,55)
               (not
                ;; def=FStar.IndefiniteDescription.fsti(49,47-49,52); use=FStar.IndefiniteDescription.fst(50,4-50,55)
                (BoxBool_proj_0 (ApplyTT @x0 @x2))))
              :qid @query.9)))
           ;; def=Prims.fst(453,36-453,100); use=FStar.IndefiniteDescription.fst(50,4-50,55)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_4 (HasType @x2 Prims.nat))
               ;; def=FStar.IndefiniteDescription.fsti(49,75-49,78); use=FStar.IndefiniteDescription.fst(50,4-50,55)
               (or
                label_5
                ;; def=FStar.IndefiniteDescription.fsti(49,75-49,78); use=FStar.IndefiniteDescription.fst(50,4-50,55)
                (BoxBool_proj_0 (ApplyTT @x0 @x2))))
              ;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(50,4-50,55)
              (Valid
               ;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(50,4-50,55)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(50,4-50,55)
               (Valid
                ;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(50,4-50,55)
                (ApplyTT @x1 @x2)))
             :qid @query.10)))
          ;; def=Prims.fst(453,29-453,100); use=FStar.IndefiniteDescription.fst(50,4-50,55)
          (and
           ;; def=FStar.IndefiniteDescription.fst(49,26-49,54); use=FStar.IndefiniteDescription.fst(50,4-50,55)
           (or
            label_6
            ;; def=FStar.IndefiniteDescription.fst(49,26-49,54); use=FStar.IndefiniteDescription.fst(50,4-50,55)
            (not
             ;; def=FStar.IndefiniteDescription.fst(49,28-49,53); use=FStar.IndefiniteDescription.fst(50,4-50,55)
             (forall ((@x2 Term))
              (! (implies
                (HasType @x2 Prims.nat)
                ;; def=FStar.IndefiniteDescription.fst(49,46-49,52); use=FStar.IndefiniteDescription.fst(50,4-50,55)
                (not
                 ;; def=FStar.IndefiniteDescription.fst(49,47-49,52); use=FStar.IndefiniteDescription.fst(50,4-50,55)
                 (BoxBool_proj_0 (ApplyTT @x0 @x2))))
               :qid @query.11))))
           ;; def=Prims.fst(453,36-453,100); use=FStar.IndefiniteDescription.fst(50,4-50,55)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.nat)
               ;; def=FStar.IndefiniteDescription.fst(49,75-49,78); use=FStar.IndefiniteDescription.fst(50,4-50,55)
               (BoxBool_proj_0 (ApplyTT @x0 @x2))
               ;; def=FStar.IndefiniteDescription.fst(50,4-50,55); use=FStar.IndefiniteDescription.fst(50,4-50,55)
               (=
                @x2
                (FStar.IndefiniteDescription.indefinite_description_ghost
                 U_zero
                 Prims.nat
                 (Tm_abs_774afb06e2b98544b58dfff786279c1d @x0))))
              ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 Prims.nat)
                  ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                  (= @x3 @x2))
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (Valid
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (ApplyTT @x1 @x3)))
                :qid @query.13)))
             :qid @query.12))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.IndefiniteDescription.stronger_markovs_principle, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; n: nat -> prop
(declare-fun Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 () Term)
; interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.IndefiniteDescription.stronger_markovs_principle; Namespace FStar.IndefiniteDescription
(assert
 (! ;; def=FStar.IndefiniteDescription.fst(48,36-48,39); use=FStar.IndefiniteDescription.fst(50,4-50,32)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
     (and
      ;; def=FStar.IndefiniteDescription.fst(48,36-48,39); use=FStar.IndefiniteDescription.fst(50,4-50,32)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.IndefiniteDescription_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
    :qid FStar.IndefiniteDescription_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
  :named FStar.IndefiniteDescription_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
; kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.IndefiniteDescription.stronger_markovs_principle; Namespace FStar.IndefiniteDescription
(assert
 (! (HasType Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 (Tm_type U_zero))
  :named kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=FStar.IndefiniteDescription.fst(56,4-56,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984))
  :named refinement_kinding_Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=FStar.IndefiniteDescription.fst(56,4-56,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.IndefiniteDescription.fsti(30,17-30,20); use=FStar.IndefiniteDescription.fst(56,4-56,36)
      (Valid
       ;; def=FStar.IndefiniteDescription.fsti(30,17-30,20); use=FStar.IndefiniteDescription.fst(56,4-56,36)
       (ApplyTT @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984 @x2)))
    :qid refinement_interpretation_Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984))
  :named refinement_interpretation_Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984))
; haseq for Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=FStar.IndefiniteDescription.fst(56,4-56,36)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984 @x0))))
    :qid haseqTm_refine_e76bd1e3fcd1369d7232ec3854a8c984))
  :named haseqTm_refine_e76bd1e3fcd1369d7232ec3854a8c984))

; Encoding query formula : forall (p: (_: Prims.nat -> Prims.GTot Prims.prop)).
;   (forall (p: Prims.pure_post Prims.nat).
;       ~(forall (n: Prims.nat). ~(p n)) /\
;       (forall (ghost_result: Prims.nat). p ghost_result ==> p ghost_result) ==>
;       (exists (x: Prims.nat). p x) /\
;       (forall (any_result: (_: Prims.nat -> Prims.GTot Prims.prop)).
;           p == any_result ==>
;           (forall (any_result: x: Prims.nat{p x}) (return_val: x: Prims.nat{p x}).
;               return_val == any_result ==> p return_val))) /\
;   (forall (p: Prims.pure_post Prims.nat).
;       ~(forall (n: Prims.nat). ~(p n)) /\
;       (forall (ghost_result: Prims.nat). p ghost_result ==> p ghost_result) ==>
;       ~(forall (n: Prims.nat). ~(p n)) /\
;       (forall (ghost_result: Prims.nat).
;           p ghost_result ==>
;           ghost_result == FStar.IndefiniteDescription.indefinite_description_ghost Prims.nat p ==>
;           (forall (return_val: Prims.nat). return_val == ghost_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let stronger_markovs_principle_prop’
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
      (HasType @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.nat))
           ;; def=FStar.IndefiniteDescription.fst(55,26-55,54); use=FStar.IndefiniteDescription.fst(56,4-56,36)
           (not
            ;; def=FStar.IndefiniteDescription.fst(55,28-55,53); use=FStar.IndefiniteDescription.fst(56,4-56,36)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.nat)
               ;; def=FStar.IndefiniteDescription.fst(55,46-55,52); use=FStar.IndefiniteDescription.fst(56,4-56,36)
               (not
                ;; def=FStar.IndefiniteDescription.fst(55,47-55,52); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                (Valid
                 ;; def=FStar.IndefiniteDescription.fst(55,47-55,52); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                 (ApplyTT @x0 @x2))))
              :qid @query.2)))
           ;; def=Prims.fst(453,36-453,100); use=FStar.IndefiniteDescription.fst(56,4-56,36)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_1 (HasType @x2 Prims.nat))
               ;; def=FStar.IndefiniteDescription.fst(55,75-55,78); use=FStar.IndefiniteDescription.fst(56,4-56,36)
               (or
                label_2
                ;; def=FStar.IndefiniteDescription.fst(55,75-55,78); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                (Valid
                 ;; def=FStar.IndefiniteDescription.fst(55,75-55,78); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                 (ApplyTT @x0 @x2))))
              ;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(56,4-56,36)
              (Valid
               ;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(56,4-56,36)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(56,4-56,36)
               (Valid
                ;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                (ApplyTT @x1 @x2)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.IndefiniteDescription.fst(56,4-56,36)
          (and
           ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=FStar.IndefiniteDescription.fst(56,35-56,36)
           (or
            label_3
            ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=FStar.IndefiniteDescription.fst(56,35-56,36)
            (exists ((@x2 Term))
             (! (and
               (HasType @x2 Prims.nat)
               ;; def=FStar.IndefiniteDescription.fsti(29,71-29,74); use=FStar.IndefiniteDescription.fst(56,35-56,36)
               (Valid
                ;; def=FStar.IndefiniteDescription.fsti(29,71-29,74); use=FStar.IndefiniteDescription.fst(56,35-56,36)
                (ApplyTT @x0 @x2)))
              :qid @query.4)))
           ;; def=Prims.fst(419,66-419,102); use=FStar.IndefiniteDescription.fst(56,4-56,36)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
               ;; def=FStar.IndefiniteDescription.fsti(29,44-29,45); use=FStar.IndefiniteDescription.fst(56,4-56,36)
               (= @x0 @x2))
              ;; def=Prims.fst(419,66-419,102); use=FStar.IndefiniteDescription.fst(56,4-56,36)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984 @x0))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (Tm_refine_e76bd1e3fcd1369d7232ec3854a8c984 @x0))
                     ;; def=Prims.fst(322,26-322,41); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                     (= @x4 @x3))
                    ;; def=Prims.fst(322,46-322,58); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                    (Valid
                     ;; def=Prims.fst(322,46-322,58); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                     (ApplyTT @x1 @x4)))
                   :qid @query.7)))
                :qid @query.6)))
             :qid @query.5))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.nat))
           ;; def=FStar.IndefiniteDescription.fsti(54,26-54,54); use=FStar.IndefiniteDescription.fst(56,4-56,36)
           (not
            ;; def=FStar.IndefiniteDescription.fsti(54,28-54,53); use=FStar.IndefiniteDescription.fst(56,4-56,36)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.nat)
               ;; def=FStar.IndefiniteDescription.fsti(54,46-54,52); use=FStar.IndefiniteDescription.fst(56,4-56,36)
               (not
                ;; def=FStar.IndefiniteDescription.fsti(54,47-54,52); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                (Valid
                 ;; def=FStar.IndefiniteDescription.fsti(54,47-54,52); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                 (ApplyTT @x0 @x2))))
              :qid @query.9)))
           ;; def=Prims.fst(453,36-453,100); use=FStar.IndefiniteDescription.fst(56,4-56,36)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_4 (HasType @x2 Prims.nat))
               ;; def=FStar.IndefiniteDescription.fsti(54,75-54,78); use=FStar.IndefiniteDescription.fst(56,4-56,36)
               (or
                label_5
                ;; def=FStar.IndefiniteDescription.fsti(54,75-54,78); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                (Valid
                 ;; def=FStar.IndefiniteDescription.fsti(54,75-54,78); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                 (ApplyTT @x0 @x2))))
              ;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(56,4-56,36)
              (Valid
               ;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(56,4-56,36)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(56,4-56,36)
               (Valid
                ;; def=Prims.fst(453,85-453,99); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                (ApplyTT @x1 @x2)))
             :qid @query.10)))
          ;; def=Prims.fst(453,29-453,100); use=FStar.IndefiniteDescription.fst(56,4-56,36)
          (and
           ;; def=FStar.IndefiniteDescription.fst(55,26-55,54); use=FStar.IndefiniteDescription.fst(56,4-56,36)
           (or
            label_6
            ;; def=FStar.IndefiniteDescription.fst(55,26-55,54); use=FStar.IndefiniteDescription.fst(56,4-56,36)
            (not
             ;; def=FStar.IndefiniteDescription.fst(55,28-55,53); use=FStar.IndefiniteDescription.fst(56,4-56,36)
             (forall ((@x2 Term))
              (! (implies
                (HasType @x2 Prims.nat)
                ;; def=FStar.IndefiniteDescription.fst(55,46-55,52); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                (not
                 ;; def=FStar.IndefiniteDescription.fst(55,47-55,52); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                 (Valid
                  ;; def=FStar.IndefiniteDescription.fst(55,47-55,52); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                  (ApplyTT @x0 @x2))))
               :qid @query.11))))
           ;; def=Prims.fst(453,36-453,100); use=FStar.IndefiniteDescription.fst(56,4-56,36)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.nat)
               ;; def=FStar.IndefiniteDescription.fst(55,75-55,78); use=FStar.IndefiniteDescription.fst(56,4-56,36)
               (Valid
                ;; def=FStar.IndefiniteDescription.fst(55,75-55,78); use=FStar.IndefiniteDescription.fst(56,4-56,36)
                (ApplyTT @x0 @x2))
               ;; def=FStar.IndefiniteDescription.fst(56,4-56,36); use=FStar.IndefiniteDescription.fst(56,4-56,36)
               (=
                @x2
                (FStar.IndefiniteDescription.indefinite_description_ghost U_zero Prims.nat @x0)))
              ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 Prims.nat)
                  ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                  (= @x3 @x2))
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (Valid
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (ApplyTT @x1 @x3)))
                :qid @query.13)))
             :qid @query.12))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.IndefiniteDescription.stronger_markovs_principle_prop, 1)
; STATUS: unsat
