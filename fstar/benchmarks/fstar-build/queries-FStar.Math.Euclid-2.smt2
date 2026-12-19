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

(declare-fun FStar.Math.Euclid.divides (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_b2c7e29a54bff76378d49ec8780b76c8 (Term Term) Term)
; q: int -> Prims.GTot prop
(declare-fun Tm_arrow_3a9c22ddc54716caa0276c05e792d97e () Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; interpretation_Tm_arrow_3a9c22ddc54716caa0276c05e792d97e
;;; Fact-ids: Name FStar.Math.Euclid.divides; Namespace FStar.Math.Euclid
(assert
 (! ;; def=Prims.fst(477,69-508,16); use=FStar.Math.Euclid.fsti(11,38-11,39)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
     (and
      ;; def=Prims.fst(477,69-508,16); use=FStar.Math.Euclid.fsti(11,38-11,39)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Math.Euclid_interpretation_Tm_arrow_3a9c22ddc54716caa0276c05e792d97e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_3a9c22ddc54716caa0276c05e792d97e))
    :qid FStar.Math.Euclid_interpretation_Tm_arrow_3a9c22ddc54716caa0276c05e792d97e))
  :named FStar.Math.Euclid_interpretation_Tm_arrow_3a9c22ddc54716caa0276c05e792d97e))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.Math.Euclid.divides
;;; Fact-ids: Name FStar.Math.Euclid.divides; Namespace FStar.Math.Euclid
(assert
 (! ;; def=FStar.Math.Euclid.fsti(11,4-11,11); use=FStar.Math.Euclid.fsti(11,4-11,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Math.Euclid.divides @x0 @x1)
     (Prims.l_Exists U_zero Prims.int (Tm_abs_b2c7e29a54bff76378d49ec8780b76c8 @x1 @x0)))
    :pattern ((FStar.Math.Euclid.divides @x0 @x1))
    :qid defn_equation_FStar.Math.Euclid.divides))
  :named defn_equation_FStar.Math.Euclid.divides))
; Equation for FStar.Math.Euclid.divides
;;; Fact-ids: Name FStar.Math.Euclid.divides; Namespace FStar.Math.Euclid
(assert
 (! ;; def=FStar.Math.Euclid.fsti(11,4-11,11); use=FStar.Math.Euclid.fsti(11,4-11,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (FStar.Math.Euclid.divides @x0 @x1))
     ;; def=FStar.Math.Euclid.fsti(11,31-11,50); use=FStar.Math.Euclid.fsti(11,31-11,50)
     (exists ((@x2 Term))
      (! (and
        (HasType @x2 Prims.int)
        ;; def=FStar.Math.Euclid.fsti(11,41-11,50); use=FStar.Math.Euclid.fsti(11,41-11,50)
        (= @x1 (Prims.op_Star @x2 @x0)))
       :qid equation_FStar.Math.Euclid.divides.1)))
    :pattern ((FStar.Math.Euclid.divides @x0 @x1))
    :qid equation_FStar.Math.Euclid.divides))
  :named equation_FStar.Math.Euclid.divides))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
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
; interpretation_Tm_abs_b2c7e29a54bff76378d49ec8780b76c8
;;; Fact-ids: Name FStar.Math.Euclid.divides; Namespace FStar.Math.Euclid
(assert
 (! ;; def=FStar.Math.Euclid.fsti(11,31-11,50); use=FStar.Math.Euclid.fsti(11,31-11,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_b2c7e29a54bff76378d49ec8780b76c8 @x1 @x2) @x0)
     (Prims.b2t (Prims.op_Equality Prims.int @x1 (Prims.op_Star @x0 @x2))))
    :pattern ((ApplyTT (Tm_abs_b2c7e29a54bff76378d49ec8780b76c8 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_b2c7e29a54bff76378d49ec8780b76c8))
  :named interpretation_Tm_abs_b2c7e29a54bff76378d49ec8780b76c8))
; kinding_Tm_arrow_3a9c22ddc54716caa0276c05e792d97e
;;; Fact-ids: Name FStar.Math.Euclid.divides; Namespace FStar.Math.Euclid
(assert
 (! (HasType Tm_arrow_3a9c22ddc54716caa0276c05e792d97e (Tm_type U_zero))
  :named kinding_Tm_arrow_3a9c22ddc54716caa0276c05e792d97e))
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
;;; Fact-ids: Name FStar.Math.Euclid.divides; Namespace FStar.Math.Euclid
(assert
 (! ;; def=FStar.Math.Euclid.fsti(11,31-11,50); use=FStar.Math.Euclid.fsti(11,31-11,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.l_Exists U_zero Prims.int (Tm_abs_b2c7e29a54bff76378d49ec8780b76c8 @x0 @x1)))
     ;; def=FStar.Math.Euclid.fsti(11,31-11,50); use=FStar.Math.Euclid.fsti(11,31-11,50)
     (exists ((@x2 Term))
      (! (and
        (HasType @x2 Prims.int)
        ;; def=FStar.Math.Euclid.fsti(11,41-11,50); use=FStar.Math.Euclid.fsti(11,41-11,50)
        (= @x0 (Prims.op_Star @x2 @x1)))
       :qid l_quant_interp_b2ad115c370c22c125d3754b4fe55e4c.1)))
    :pattern
     ((Valid (Prims.l_Exists U_zero Prims.int (Tm_abs_b2c7e29a54bff76378d49ec8780b76c8 @x0 @x1))))
    :qid l_quant_interp_b2ad115c370c22c125d3754b4fe55e4c))
  :named l_quant_interp_b2ad115c370c22c125d3754b4fe55e4c))
; Lemma: FStar.Math.Euclid.divides_reflexive
;;; Fact-ids: Name FStar.Math.Euclid.divides_reflexive; Namespace FStar.Math.Euclid
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.int)
     ;; def=FStar.Math.Euclid.fsti(13,38-13,53); use=FStar.Math.Euclid.fst(30,4-30,21)
     (Valid
      ;; def=FStar.Math.Euclid.fsti(13,38-13,53); use=FStar.Math.Euclid.fst(30,4-30,21)
      (FStar.Math.Euclid.divides @x0 @x0)))
    :pattern ((FStar.Math.Euclid.divides @x0 @x0))
    :qid lemma_FStar.Math.Euclid.divides_reflexive))
  :named lemma_FStar.Math.Euclid.divides_reflexive))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Star @x0 @x1) (BoxInt (* (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid primitive_Prims.op_Star))
  :named primitive_Prims.op_Star))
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
;;; Fact-ids: Name FStar.Math.Euclid.divides; Namespace FStar.Math.Euclid
(assert
 (! ;; def=FStar.Math.Euclid.fsti(11,4-11,11); use=FStar.Math.Euclid.fsti(11,4-11,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (FStar.Math.Euclid.divides @x0 @x1) Prims.prop))
    :pattern ((FStar.Math.Euclid.divides @x0 @x1))
    :qid typing_FStar.Math.Euclid.divides))
  :named typing_FStar.Math.Euclid.divides))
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
; free var typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Star @x0 @x1) Prims.int))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid typing_Prims.op_Star))
  :named typing_Prims.op_Star))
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
; typing_Tm_abs_b2c7e29a54bff76378d49ec8780b76c8
;;; Fact-ids: Name FStar.Math.Euclid.divides; Namespace FStar.Math.Euclid
(assert
 (! ;; def=FStar.Math.Euclid.fsti(11,31-11,50); use=FStar.Math.Euclid.fsti(11,31-11,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_b2c7e29a54bff76378d49ec8780b76c8 @x0 @x1)
     Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
    :pattern ((Tm_abs_b2c7e29a54bff76378d49ec8780b76c8 @x0 @x1))
    :qid typing_Tm_abs_b2c7e29a54bff76378d49ec8780b76c8))
  :named typing_Tm_abs_b2c7e29a54bff76378d49ec8780b76c8))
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
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_8910ef7202dbe141def41eeeede9261e (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Euclid.fst(34,23-34,34); use=FStar.Math.Euclid.fst(34,23-34,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_8910ef7202dbe141def41eeeede9261e @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8910ef7202dbe141def41eeeede9261e @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8910ef7202dbe141def41eeeede9261e))
  :named refinement_kinding_Tm_refine_8910ef7202dbe141def41eeeede9261e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Euclid.fst(34,23-34,34); use=FStar.Math.Euclid.fst(34,23-34,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8910ef7202dbe141def41eeeede9261e @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Math.Euclid.fst(34,23-34,34); use=FStar.Math.Euclid.fst(34,23-34,34)
      (= @x2 (Prims.op_Star @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8910ef7202dbe141def41eeeede9261e @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_8910ef7202dbe141def41eeeede9261e))
  :named refinement_interpretation_Tm_refine_8910ef7202dbe141def41eeeede9261e))
; haseq for Tm_refine_8910ef7202dbe141def41eeeede9261e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Euclid.fst(34,23-34,34); use=FStar.Math.Euclid.fst(34,23-34,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8910ef7202dbe141def41eeeede9261e @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8910ef7202dbe141def41eeeede9261e @x0 @x1 @x2))))
    :qid haseqTm_refine_8910ef7202dbe141def41eeeede9261e))
  :named haseqTm_refine_8910ef7202dbe141def41eeeede9261e))


(declare-fun Tm_refine_a19e897ac83def52785a39947a914082 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(117,16-117,31); use=FStar.Math.Euclid.fst(34,19-34,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a19e897ac83def52785a39947a914082))
  :named refinement_kinding_Tm_refine_a19e897ac83def52785a39947a914082))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(117,16-117,31); use=FStar.Math.Euclid.fst(34,19-34,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a19e897ac83def52785a39947a914082 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(117,16-117,31); use=FStar.Math.Euclid.fst(34,19-34,34)
      (exists ((@x4 Term))
       (! (and
         (HasType @x4 Prims.int)
         ;; def=FStar.Math.Euclid.fst(40,29-40,39); use=FStar.Math.Euclid.fst(34,19-34,34)
         (= @x2 (Prims.op_Star @x4 @x3)))
        :qid refinement_interpretation_Tm_refine_a19e897ac83def52785a39947a914082.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a19e897ac83def52785a39947a914082 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a19e897ac83def52785a39947a914082))
  :named refinement_interpretation_Tm_refine_a19e897ac83def52785a39947a914082))
; haseq for Tm_refine_a19e897ac83def52785a39947a914082
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(117,16-117,31); use=FStar.Math.Euclid.fst(34,19-34,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x1))))
    :qid haseqTm_refine_a19e897ac83def52785a39947a914082))
  :named haseqTm_refine_a19e897ac83def52785a39947a914082))
; x: int -> _: squash (c == x * b) -> squash (exists (x: int). c == x * a)
(declare-fun Tm_arrow_681f23827d05d2ae20a9f3bc4e007273 (Term Term Term) Term)
; kinding_Tm_arrow_681f23827d05d2ae20a9f3bc4e007273
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Math.Euclid.fst(34,19-34,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_681f23827d05d2ae20a9f3bc4e007273 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_681f23827d05d2ae20a9f3bc4e007273 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_681f23827d05d2ae20a9f3bc4e007273))
  :named kinding_Tm_arrow_681f23827d05d2ae20a9f3bc4e007273))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Math.Euclid.fst(34,19-34,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_681f23827d05d2ae20a9f3bc4e007273 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_681f23827d05d2ae20a9f3bc4e007273 @x2 @x3 @x4)))
    :qid FStar.Math.Euclid_pre_typing_Tm_arrow_681f23827d05d2ae20a9f3bc4e007273))
  :named FStar.Math.Euclid_pre_typing_Tm_arrow_681f23827d05d2ae20a9f3bc4e007273))
; interpretation_Tm_arrow_681f23827d05d2ae20a9f3bc4e007273
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Math.Euclid.fst(34,19-34,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_681f23827d05d2ae20a9f3bc4e007273 @x1 @x2 @x3))
     (and
      ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Math.Euclid.fst(34,19-34,34)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 Prims.int)
          (HasType @x5 (Tm_refine_8910ef7202dbe141def41eeeede9261e @x1 @x4 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_a19e897ac83def52785a39947a914082 @x1 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Math.Euclid_interpretation_Tm_arrow_681f23827d05d2ae20a9f3bc4e007273.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Math.Euclid.fst(34,19-34,34)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 Prims.int) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Math.Euclid_interpretation_Tm_arrow_681f23827d05d2ae20a9f3bc4e007273.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_681f23827d05d2ae20a9f3bc4e007273 @x1 @x2 @x3)))
    :qid FStar.Math.Euclid_interpretation_Tm_arrow_681f23827d05d2ae20a9f3bc4e007273))
  :named FStar.Math.Euclid_interpretation_Tm_arrow_681f23827d05d2ae20a9f3bc4e007273))


; x: int -> _: squash (b == x * a) -> squash (divides a c)
(declare-fun Tm_arrow_eee3f2a5b66cd16743d799af98793667 (Term Term Term) Term)
; kinding_Tm_arrow_eee3f2a5b66cd16743d799af98793667
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Math.Euclid.fst(34,19-34,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eee3f2a5b66cd16743d799af98793667 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_eee3f2a5b66cd16743d799af98793667 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_eee3f2a5b66cd16743d799af98793667))
  :named kinding_Tm_arrow_eee3f2a5b66cd16743d799af98793667))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Math.Euclid.fst(34,19-34,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_eee3f2a5b66cd16743d799af98793667 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_eee3f2a5b66cd16743d799af98793667 @x2 @x3 @x4)))
    :qid FStar.Math.Euclid_pre_typing_Tm_arrow_eee3f2a5b66cd16743d799af98793667))
  :named FStar.Math.Euclid_pre_typing_Tm_arrow_eee3f2a5b66cd16743d799af98793667))
; interpretation_Tm_arrow_eee3f2a5b66cd16743d799af98793667
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Math.Euclid.fst(34,19-34,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eee3f2a5b66cd16743d799af98793667 @x1 @x2 @x3))
     (and
      ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Math.Euclid.fst(34,19-34,34)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 Prims.int)
          (HasType @x5 (Tm_refine_8910ef7202dbe141def41eeeede9261e @x1 @x4 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) (Prims.squash (FStar.Math.Euclid.divides @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Math.Euclid_interpretation_Tm_arrow_eee3f2a5b66cd16743d799af98793667.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Math.Euclid.fst(34,19-34,34)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 Prims.int) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Math.Euclid_interpretation_Tm_arrow_eee3f2a5b66cd16743d799af98793667.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eee3f2a5b66cd16743d799af98793667 @x1 @x2 @x3)))
    :qid FStar.Math.Euclid_interpretation_Tm_arrow_eee3f2a5b66cd16743d799af98793667))
  :named FStar.Math.Euclid_interpretation_Tm_arrow_eee3f2a5b66cd16743d799af98793667))
; Encoding query formula : forall (a: Prims.int) (b: Prims.int) (c: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.divides a b /\ FStar.Math.Euclid.divides b c /\
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.divides a c ==> p pure_result) ==>
;     (exists (x: Prims.int). b == x * a) /\
;     (forall (any_result: Prims.unit).
;         (forall (q1: Prims.int) (_pf: Prims.squash (b == q1 * a)).
;             (* - Could not prove post-condition *)
;             (exists (x: Prims.int). c == x * b) /\
;             (forall (any_result: Prims.unit).
;                 (forall (q2: Prims.int) (_pf2: Prims.squash (c == q2 * b)).
;                     (* - Could not prove post-condition *)
;                     forall (_: Prims.unit). (* - Could not prove post-condition *) c == q1 * q2 * a) /\
;                 (forall (any_result:
;                     (x: Prims.int -> _: Prims.squash (c == x * b)
;                         -> Prims.squash (exists (x: Prims.int). c == x * a)))
;                     (any_result: Prims.squash (exists (x: Prims.int). c == x * a)).
;                     (exists (x: Prims.int). c == x * a) ==> FStar.Math.Euclid.divides a c))) /\
;         (forall (any_result:
;             (x: Prims.int -> _: Prims.squash (b == x * a)
;                 -> Prims.squash (FStar.Math.Euclid.divides a c)))
;             (any_result: Prims.squash (FStar.Math.Euclid.divides a c))
;             (any_result: Prims.squash (FStar.Math.Euclid.divides a c)).
;             p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let divides_transitive’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int) (HasType @x2 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(16,12-16,25); use=FStar.Math.Euclid.fst(34,19-34,34)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(16,12-16,25); use=FStar.Math.Euclid.fst(34,19-34,34)
           (FStar.Math.Euclid.divides @x0 @x1))
          ;; def=FStar.Math.Euclid.fsti(16,29-16,42); use=FStar.Math.Euclid.fst(34,19-34,34)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(16,29-16,42); use=FStar.Math.Euclid.fst(34,19-34,34)
           (FStar.Math.Euclid.divides @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(34,19-34,34)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(17,12-17,25); use=FStar.Math.Euclid.fst(34,19-34,34)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(17,12-17,25); use=FStar.Math.Euclid.fst(34,19-34,34)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(17,12-17,25); use=FStar.Math.Euclid.fst(34,19-34,34)
                (FStar.Math.Euclid.divides @x0 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(34,19-34,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(34,19-34,34)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(34,19-34,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(34,19-34,34)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(34,19-34,34)
         (and
          ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Math.Euclid.fst(34,19-34,34)
          (or
           label_3
           ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Math.Euclid.fst(34,19-34,34)
           (exists ((@x4 Term))
            (! (and
              (HasType @x4 Prims.int)
              ;; def=FStar.Math.Euclid.fst(34,23-34,34); use=FStar.Math.Euclid.fst(34,23-34,34)
              (= @x1 (Prims.op_Star @x4 @x0)))
             :qid @query.3)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(34,19-34,34)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 Prims.unit)
             ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(34,19-34,34)
             (and
              ;; def=FStar.Math.Euclid.fst(34,19-34,34); use=FStar.Math.Euclid.fst(34,19-34,34)
              (forall ((@x5 Term) (@x6 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.int)
                  (HasType @x6 (Tm_refine_8910ef7202dbe141def41eeeede9261e @x1 @x5 @x0)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(34,19-34,34)
                 (and
                  ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Math.Euclid.fst(37,21-37,36)
                  (or
                   label_4
                   ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Math.Euclid.fst(34,19-34,34)
                   (exists ((@x7 Term))
                    (! (and
                      (HasType @x7 Prims.int)
                      ;; def=FStar.Math.Euclid.fst(37,25-37,36); use=FStar.Math.Euclid.fst(34,19-34,34)
                      (= @x2 (Prims.op_Star @x7 @x1)))
                     :qid @query.6)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(34,19-34,34)
                  (forall ((@x7 Term))
                   (! (implies
                     (HasType @x7 Prims.unit)
                     ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(34,19-34,34)
                     (and
                      ;; def=FStar.Math.Euclid.fst(37,21-37,36); use=FStar.Math.Euclid.fst(34,19-34,34)
                      (forall ((@x8 Term) (@x9 Term))
                       (! (implies
                         (and
                          (HasType @x8 Prims.int)
                          (HasType @x9 (Tm_refine_8910ef7202dbe141def41eeeede9261e @x2 @x8 @x1)))
                         ;; def=FStar.Math.Euclid.fst(40,9-42,8); use=FStar.Math.Euclid.fst(34,19-34,34)
                         (forall ((@x10 Term))
                          (! (implies
                            (HasType @x10 Prims.unit)
                            ;; def=FStar.Math.Euclid.fst(40,29-40,39); use=FStar.Math.Euclid.fst(42,6-42,8)
                            (or
                             label_5
                             ;; def=FStar.Math.Euclid.fst(40,29-40,39); use=FStar.Math.Euclid.fst(34,19-34,34)
                             (= @x2 (Prims.op_Star (Prims.op_Star @x5 @x8) @x0))))
                           :qid @query.9)))
                        :qid @query.8))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(34,19-34,34)
                      (forall ((@x8 Term))
                       (! (implies
                         (HasType @x8 (Tm_arrow_681f23827d05d2ae20a9f3bc4e007273 @x2 @x1 @x0))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(34,19-34,34)
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 (Tm_refine_a19e897ac83def52785a39947a914082 @x2 @x0))
                             ;; def=FStar.Classical.Sugar.fsti(117,16-117,31); use=FStar.Math.Euclid.fst(34,19-34,34)
                             (exists ((@x10 Term))
                              (! (and
                                (HasType @x10 Prims.int)
                                ;; def=FStar.Math.Euclid.fst(40,29-40,39); use=FStar.Math.Euclid.fst(34,19-34,34)
                                (= @x2 (Prims.op_Star @x10 @x0)))
                               :qid @query.12)))
                            ;; def=FStar.Math.Euclid.fst(35,10-35,23); use=FStar.Math.Euclid.fst(37,21-37,36)
                            (or
                             label_6
                             ;; def=FStar.Math.Euclid.fst(35,10-35,23); use=FStar.Math.Euclid.fst(34,19-34,34)
                             (Valid
                              ;; def=FStar.Math.Euclid.fst(35,10-35,23); use=FStar.Math.Euclid.fst(34,19-34,34)
                              (FStar.Math.Euclid.divides @x0 @x2))))
                           :qid @query.11)))
                        :qid @query.10))))
                    :qid @query.7))))
                :qid @query.5))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(34,19-34,34)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 (Tm_arrow_eee3f2a5b66cd16743d799af98793667 @x1 @x0 @x2))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(34,19-34,34)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Prims.squash (FStar.Math.Euclid.divides @x0 @x2)))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(34,19-34,34)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 (Prims.squash (FStar.Math.Euclid.divides @x0 @x2)))
                       ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Euclid.fst(34,19-34,34)
                       (Valid
                        ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Euclid.fst(34,19-34,34)
                        (ApplyTT @x3 @x7)))
                      :qid @query.15)))
                   :qid @query.14)))
                :qid @query.13))))
            :qid @query.4))))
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

; QUERY ID: (FStar.Math.Euclid.divides_transitive, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Minus (Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (= (Prims.op_Minus @x0) (BoxInt (- (BoxInt_proj_0 @x0))))
    :pattern ((Prims.op_Minus @x0))
    :qid primitive_Prims.op_Minus))
  :named primitive_Prims.op_Minus))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
; free var typing
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.op_Minus @x0) Prims.int))
    :pattern ((Prims.op_Minus @x0))
    :qid typing_Prims.op_Minus))
  :named typing_Prims.op_Minus))
; free var typing
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     (HasType (Prims.op_disEquality @x0 @x1 @x2) Prims.bool))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid typing_Prims.op_disEquality))
  :named typing_Prims.op_disEquality))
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
(declare-fun Tm_refine_a19e897ac83def52785a39947a914082 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Euclid.fst(47,58-47,81); use=FStar.Math.Euclid.fst(46,2-56,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a19e897ac83def52785a39947a914082))
  :named refinement_kinding_Tm_refine_a19e897ac83def52785a39947a914082))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Euclid.fst(47,58-47,81); use=FStar.Math.Euclid.fst(46,2-56,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a19e897ac83def52785a39947a914082 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Math.Euclid.fst(47,58-47,81); use=FStar.Math.Euclid.fst(46,2-56,31)
      (exists ((@x4 Term))
       (! (and
         (HasType @x4 Prims.int)
         ;; def=FStar.Math.Euclid.fst(47,70-47,80); use=FStar.Math.Euclid.fst(46,2-56,31)
         (= @x2 (Prims.op_Star @x4 @x3)))
        :qid refinement_interpretation_Tm_refine_a19e897ac83def52785a39947a914082.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a19e897ac83def52785a39947a914082 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a19e897ac83def52785a39947a914082))
  :named refinement_interpretation_Tm_refine_a19e897ac83def52785a39947a914082))
; haseq for Tm_refine_a19e897ac83def52785a39947a914082
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Euclid.fst(47,58-47,81); use=FStar.Math.Euclid.fst(46,2-56,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x1))))
    :qid haseqTm_refine_a19e897ac83def52785a39947a914082))
  :named haseqTm_refine_a19e897ac83def52785a39947a914082))
(declare-fun Tm_refine_40a72ceee769f3ee956c40e6fdf9381a (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(47,14-47,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named refinement_kinding_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(47,14-47,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Euclid.fst(47,70-47,80); use=FStar.Math.Euclid.fst(47,14-47,25)
      (= @x2 (Prims.op_Star @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named refinement_interpretation_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
; haseq for Tm_refine_40a72ceee769f3ee956c40e6fdf9381a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(47,14-47,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1))))
    :qid haseqTm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named haseqTm_refine_40a72ceee769f3ee956c40e6fdf9381a))



(declare-fun Tm_refine_f8e2d85fb350fa531f0e46921378c25b (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Euclid.fst(47,26-47,43); use=FStar.Math.Euclid.fst(46,2-56,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f8e2d85fb350fa531f0e46921378c25b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f8e2d85fb350fa531f0e46921378c25b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f8e2d85fb350fa531f0e46921378c25b))
  :named refinement_kinding_Tm_refine_f8e2d85fb350fa531f0e46921378c25b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Euclid.fst(47,26-47,43); use=FStar.Math.Euclid.fst(46,2-56,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f8e2d85fb350fa531f0e46921378c25b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Math.Euclid.fst(47,26-47,43); use=FStar.Math.Euclid.fst(46,2-56,31)
      (or
       ;; def=FStar.Math.Euclid.fst(47,27-47,32); use=FStar.Math.Euclid.fst(46,2-56,31)
       (= @x2 @x3)
       ;; def=FStar.Math.Euclid.fst(47,36-47,42); use=FStar.Math.Euclid.fst(46,2-56,31)
       (= @x2 (Prims.op_Minus @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f8e2d85fb350fa531f0e46921378c25b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f8e2d85fb350fa531f0e46921378c25b))
  :named refinement_interpretation_Tm_refine_f8e2d85fb350fa531f0e46921378c25b))
; haseq for Tm_refine_f8e2d85fb350fa531f0e46921378c25b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Euclid.fst(47,26-47,43); use=FStar.Math.Euclid.fst(46,2-56,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f8e2d85fb350fa531f0e46921378c25b @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f8e2d85fb350fa531f0e46921378c25b @x0 @x1))))
    :qid haseqTm_refine_f8e2d85fb350fa531f0e46921378c25b))
  :named haseqTm_refine_f8e2d85fb350fa531f0e46921378c25b))
; x: int{b = x * a} -> Prims.GTot (squash (a = b \/ a = - b))
(declare-fun Tm_arrow_e21b3bac726a4faf522c66fe6768547b (Term Term) Term)
; kinding_Tm_arrow_e21b3bac726a4faf522c66fe6768547b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(46,2-56,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_e21b3bac726a4faf522c66fe6768547b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_e21b3bac726a4faf522c66fe6768547b @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_e21b3bac726a4faf522c66fe6768547b))
  :named kinding_Tm_arrow_e21b3bac726a4faf522c66fe6768547b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(46,2-56,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e21b3bac726a4faf522c66fe6768547b @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e21b3bac726a4faf522c66fe6768547b @x2 @x3)))
    :qid FStar.Math.Euclid_pre_typing_Tm_arrow_e21b3bac726a4faf522c66fe6768547b))
  :named FStar.Math.Euclid_pre_typing_Tm_arrow_e21b3bac726a4faf522c66fe6768547b))
; interpretation_Tm_arrow_e21b3bac726a4faf522c66fe6768547b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(46,2-56,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e21b3bac726a4faf522c66fe6768547b @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(46,2-56,31)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x1 @x2))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_f8e2d85fb350fa531f0e46921378c25b @x2 @x1)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Math.Euclid_interpretation_Tm_arrow_e21b3bac726a4faf522c66fe6768547b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e21b3bac726a4faf522c66fe6768547b @x1 @x2)))
    :qid FStar.Math.Euclid_interpretation_Tm_arrow_e21b3bac726a4faf522c66fe6768547b))
  :named FStar.Math.Euclid_interpretation_Tm_arrow_e21b3bac726a4faf522c66fe6768547b))
; Encoding query formula : forall (a: Prims.int) (b: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.divides a b /\ FStar.Math.Euclid.divides b a /\
;     (forall (pure_result: Prims.unit). a = b \/ a = - b ==> p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (a <> 0 == true ==>
;           (exists (q1: Prims.int). b = q1 * a) /\
;           (forall (any_result: Prims.unit)
;               (any_result: Prims.squash (exists (q1: Prims.int). b = q1 * a)).
;               (forall (q1: x: Prims.int{b = x * a}).
;                   (* - Could not prove post-condition *)
;                   (exists (q2: Prims.int). a = q2 * b) /\
;                   (forall (any_result: Prims.unit)
;                       (any_result: Prims.squash (exists (q2: Prims.int). a = q2 * b))
;                       (q2: x: Prims.int{a = x * b}).
;                       (* - Could not prove post-condition *)
;                       b = q1 * a /\
;                       (forall (pure_result: Prims.unit).
;                           b = q1 * a ==>
;                           a = q2 * b /\
;                           (forall (pure_result: Prims.unit).
;                               a = q2 * b ==>
;                               b = q1 * (q2 * b) /\
;                               (forall (pure_result: Prims.unit).
;                                   b = q1 * (q2 * b) ==>
;                                   (forall (pure_result: Prims.unit).
;                                       q1 * q2 * b = q1 * (q2 * b) ==>
;                                       b = q1 * q2 * b /\
;                                       (forall (pure_result: Prims.unit).
;                                           b = 0 \/ q1 * q2 = 1 ==>
;                                           q1 * q2 = 1 /\
;                                           (forall (pure_result: Prims.unit).
;                                               q1 = 1 /\ q2 = 1 \/ q1 = -1 /\ q2 = -1 ==>
;                                               a = b \/ a = - b)))))))) /\
;               (forall (any_result:
;                   (x: Prims.int{b = x * a} -> Prims.GTot (Prims.squash (a = b \/ a = - b))))
;                   (pure_result: Prims.unit).
;                   a = b \/ a = - b ==> k pure_result))) /\
;         (~(a <> 0 = true) ==>
;           (forall (b: Prims.bool). a <> 0 == b ==> (forall (any_result: Prims.unit). k any_result)))
;     )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let divide_antisym’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(20,12-20,25); use=FStar.Math.Euclid.fst(46,2-56,31)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(20,12-20,25); use=FStar.Math.Euclid.fst(46,2-56,31)
           (FStar.Math.Euclid.divides @x0 @x1))
          ;; def=FStar.Math.Euclid.fsti(20,29-20,42); use=FStar.Math.Euclid.fst(46,2-56,31)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(20,29-20,42); use=FStar.Math.Euclid.fst(46,2-56,31)
           (FStar.Math.Euclid.divides @x1 @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(46,2-56,31)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(21,12-21,27); use=FStar.Math.Euclid.fst(46,2-56,31)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(21,12-21,17); use=FStar.Math.Euclid.fst(46,2-56,31)
               (= @x0 @x1)
               ;; def=FStar.Math.Euclid.fsti(21,21-21,27); use=FStar.Math.Euclid.fst(46,2-56,31)
               (= @x0 (Prims.op_Minus @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(46,2-56,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(46,2-56,31)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(46,2-56,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(46,2-56,31)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.Math.Euclid.fst(46,2-56,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(368,4-368,99); use=FStar.Math.Euclid.fst(46,2-56,31)
             (forall ((@x4 Term))
              (! (implies
                ;; def=Prims.fst(368,75-368,81); use=FStar.Math.Euclid.fst(46,2-56,31)
                (Valid
                 ;; def=Prims.fst(368,75-368,81); use=FStar.Math.Euclid.fst(46,2-56,31)
                 (ApplyTT @x2 @x4))
                ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Euclid.fst(46,2-56,31)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Euclid.fst(46,2-56,31)
                 (ApplyTT @x3 @x4)))
               :weight 0
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.Math.Euclid.fst(46,2-56,31)
            (and
             (implies
              ;; def=FStar.Math.Euclid.fst(46,5-46,11); use=FStar.Math.Euclid.fst(46,5-46,11)
              (= (Prims.op_disEquality Prims.int @x0 (BoxInt 0)) (BoxBool true))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(46,2-56,31)
              (and
               ;; def=FStar.Math.Euclid.fst(47,58-47,81); use=FStar.Math.Euclid.fst(47,45-47,47)
               (or
                label_3
                ;; def=FStar.Math.Euclid.fst(47,58-47,81); use=FStar.Math.Euclid.fst(47,45-47,47)
                (exists ((@x4 Term))
                 (! (and
                   (HasType @x4 Prims.int)
                   ;; def=FStar.Math.Euclid.fst(47,70-47,80); use=FStar.Math.Euclid.fst(47,45-47,47)
                   (= @x1 (Prims.op_Star @x4 @x0)))
                  :qid @query.5)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(46,2-56,31)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 Prims.unit)
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(46,2-56,31)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 (Tm_refine_a19e897ac83def52785a39947a914082 @x1 @x0))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(46,2-56,31)
                     (and
                      ;; def=FStar.Math.Euclid.fst(46,2-56,31); use=FStar.Math.Euclid.fst(46,2-56,31)
                      (forall ((@x6 Term))
                       (! (implies
                         (HasType @x6 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x1 @x0))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(49,8-56,30)
                         (and
                          ;; def=FStar.Math.Euclid.fst(49,62-49,85); use=FStar.Math.Euclid.fst(49,49-49,51)
                          (or
                           label_4
                           ;; def=FStar.Math.Euclid.fst(49,62-49,85); use=FStar.Math.Euclid.fst(49,49-49,51)
                           (exists ((@x7 Term))
                            (! (and
                              (HasType @x7 Prims.int)
                              ;; def=FStar.Math.Euclid.fst(49,74-49,84); use=FStar.Math.Euclid.fst(49,49-49,51)
                              (= @x0 (Prims.op_Star @x7 @x1)))
                             :qid @query.9)))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(49,8-56,30)
                          (forall ((@x7 Term))
                           (! (implies
                             (HasType @x7 Prims.unit)
                             ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(49,8-56,30)
                             (forall ((@x8 Term))
                              (! (implies
                                (HasType @x8 (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x1))
                                ;; def=FStar.Math.Euclid.fst(49,8-56,30); use=FStar.Math.Euclid.fst(49,8-56,30)
                                (forall ((@x9 Term))
                                 (! (implies
                                   (HasType @x9 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1))
                                   ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(51,12-51,18)
                                   (and
                                    ;; def=FStar.Math.Euclid.fst(51,19-51,31); use=FStar.Math.Euclid.fst(51,12-51,18)
                                    (or
                                     label_5
                                     ;; def=FStar.Math.Euclid.fst(51,19-51,31); use=FStar.Math.Euclid.fst(51,12-51,18)
                                     (= @x1 (Prims.op_Star @x6 @x0)))
                                    ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(51,12-51,18)
                                    (forall ((@x10 Term))
                                     (! (implies
                                       (and
                                        (HasType @x10 Prims.unit)
                                        ;; def=FStar.Math.Euclid.fst(51,19-51,31); use=FStar.Math.Euclid.fst(51,12-51,18)
                                        (= @x1 (Prims.op_Star @x6 @x0)))
                                       ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(52,12-52,18)
                                       (and
                                        ;; def=FStar.Math.Euclid.fst(52,19-52,31); use=FStar.Math.Euclid.fst(52,12-52,18)
                                        (or
                                         label_6
                                         ;; def=FStar.Math.Euclid.fst(52,19-52,31); use=FStar.Math.Euclid.fst(52,12-52,18)
                                         (= @x0 (Prims.op_Star @x9 @x1)))
                                        ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(52,12-52,18)
                                        (forall ((@x11 Term))
                                         (! (implies
                                           (and
                                            (HasType @x11 Prims.unit)
                                            ;; def=FStar.Math.Euclid.fst(52,19-52,31); use=FStar.Math.Euclid.fst(52,12-52,18)
                                            (= @x0 (Prims.op_Star @x9 @x1)))
                                           ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(53,12-53,18)
                                           (and
                                            ;; def=FStar.Math.Euclid.fst(53,19-53,38); use=FStar.Math.Euclid.fst(53,12-53,18)
                                            (or
                                             label_7
                                             ;; def=FStar.Math.Euclid.fst(53,19-53,38); use=FStar.Math.Euclid.fst(53,12-53,18)
                                             (= @x1 (Prims.op_Star @x6 (Prims.op_Star @x9 @x1))))
                                            ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(53,12-53,18)
                                            (forall ((@x12 Term))
                                             (! (implies
                                               (and
                                                (HasType @x12 Prims.unit)
                                                ;; def=FStar.Math.Euclid.fst(53,19-53,38); use=FStar.Math.Euclid.fst(53,12-53,18)
                                                (= @x1 (Prims.op_Star @x6 (Prims.op_Star @x9 @x1))))
                                               ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(54,12-54,27)
                                               (forall ((@x13 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x13 Prims.unit)
                                                   ;; def=FStar.Math.Lemmas.fsti(66,2-66,27); use=FStar.Math.Euclid.fst(54,12-54,27)
                                                   (=
                                                    (Prims.op_Star (Prims.op_Star @x6 @x9) @x1)
                                                    (Prims.op_Star @x6 (Prims.op_Star @x9 @x1))))
                                                  ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(55,12-55,24)
                                                  (and
                                                   ;; def=FStar.Math.Euclid.fst(9,45-9,54); use=FStar.Math.Euclid.fst(55,12-55,24)
                                                   (or
                                                    label_8
                                                    ;; def=FStar.Math.Euclid.fst(9,45-9,54); use=FStar.Math.Euclid.fst(55,12-55,24)
                                                    (=
                                                     @x1
                                                     (Prims.op_Star (Prims.op_Star @x6 @x9) @x1)))
                                                   ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(55,12-55,24)
                                                   (forall ((@x14 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x14 Prims.unit)
                                                       ;; def=FStar.Math.Euclid.fst(9,65-9,79); use=FStar.Math.Euclid.fst(55,12-55,24)
                                                       (or
                                                        ;; def=FStar.Math.Euclid.fst(9,65-9,70); use=FStar.Math.Euclid.fst(55,12-55,24)
                                                        (= @x1 (BoxInt 0))
                                                        ;; def=FStar.Math.Euclid.fst(9,74-9,79); use=FStar.Math.Euclid.fst(55,12-55,24)
                                                        (= (Prims.op_Star @x6 @x9) (BoxInt 1))))
                                                      ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(56,12-56,23)
                                                      (and
                                                       ;; def=FStar.Math.Euclid.fst(13,12-13,21); use=FStar.Math.Euclid.fst(56,12-56,23)
                                                       (or
                                                        label_9
                                                        ;; def=FStar.Math.Euclid.fst(13,12-13,21); use=FStar.Math.Euclid.fst(56,12-56,23)
                                                        (= (Prims.op_Star @x6 @x9) (BoxInt 1)))
                                                       ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(56,12-56,23)
                                                       (forall ((@x15 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x15 Prims.unit)
                                                           ;; def=FStar.Math.Euclid.fst(14,11-14,49); use=FStar.Math.Euclid.fst(56,12-56,23)
                                                           (or
                                                            ;; def=FStar.Math.Euclid.fst(14,11-14,27); use=FStar.Math.Euclid.fst(56,12-56,23)
                                                            (and
                                                             ;; def=FStar.Math.Euclid.fst(14,12-14,17); use=FStar.Math.Euclid.fst(56,12-56,23)
                                                             (= @x6 (BoxInt 1))
                                                             ;; def=FStar.Math.Euclid.fst(14,21-14,26); use=FStar.Math.Euclid.fst(56,12-56,23)
                                                             (= @x9 (BoxInt 1)))
                                                            ;; def=FStar.Math.Euclid.fst(14,31-14,49); use=FStar.Math.Euclid.fst(56,12-56,23)
                                                            (and
                                                             ;; def=FStar.Math.Euclid.fst(14,32-14,38); use=FStar.Math.Euclid.fst(56,12-56,23)
                                                             (= @x6 (BoxInt -1))
                                                             ;; def=FStar.Math.Euclid.fst(14,42-14,48); use=FStar.Math.Euclid.fst(56,12-56,23)
                                                             (= @x9 (BoxInt -1)))))
                                                          ;; def=FStar.Math.Euclid.fst(49,30-49,47); use=FStar.Math.Euclid.fst(56,12-56,29)
                                                          (or
                                                           label_10
                                                           ;; def=FStar.Math.Euclid.fst(49,31-49,36); use=FStar.Math.Euclid.fst(56,12-56,29)
                                                           (= @x0 @x1)
                                                           ;; def=FStar.Math.Euclid.fst(49,40-49,46); use=FStar.Math.Euclid.fst(56,12-56,29)
                                                           (= @x0 (Prims.op_Minus @x1))))
                                                         :qid @query.18))))
                                                     :qid @query.17))))
                                                 :qid @query.16)))
                                              :qid @query.15))))
                                          :qid @query.14))))
                                      :qid @query.13))))
                                  :qid @query.12)))
                               :qid @query.11)))
                            :qid @query.10))))
                        :qid @query.8))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(46,2-56,31)
                      (forall ((@x6 Term))
                       (! (implies
                         (HasType @x6 (Tm_arrow_e21b3bac726a4faf522c66fe6768547b @x1 @x0))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(47,14-47,25)
                         (forall ((@x7 Term))
                          (! (implies
                            (and
                             (HasType @x7 Prims.unit)
                             ;; def=FStar.Math.Euclid.fst(47,26-47,43); use=FStar.Math.Euclid.fst(47,14-47,25)
                             (or
                              ;; def=FStar.Math.Euclid.fst(47,27-47,32); use=FStar.Math.Euclid.fst(47,14-47,25)
                              (= @x0 @x1)
                              ;; def=FStar.Math.Euclid.fst(47,36-47,42); use=FStar.Math.Euclid.fst(47,14-47,25)
                              (= @x0 (Prims.op_Minus @x1))))
                            ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(47,14-47,25)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(47,14-47,25)
                             (ApplyTT @x3 @x7)))
                           :qid @query.20)))
                        :qid @query.19))))
                    :qid @query.7)))
                 :qid @query.6))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.Math.Euclid.fst(46,2-56,31)
              (not
               ;; def=FStar.Math.Euclid.fst(46,5-46,11); use=FStar.Math.Euclid.fst(46,5-46,11)
               (= (Prims.op_disEquality Prims.int @x0 (BoxInt 0)) (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.Math.Euclid.fst(46,2-56,31)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.bool)
                  ;; def=FStar.Math.Euclid.fst(46,2-56,31); use=FStar.Math.Euclid.fst(46,2-56,31)
                  (= (Prims.op_disEquality Prims.int @x0 (BoxInt 0)) @x4))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(46,2-56,31)
                 (forall ((@x5 Term))
                  (! (implies
                    (HasType @x5 Prims.unit)
                    ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Euclid.fst(46,2-56,31)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Euclid.fst(46,2-56,31)
                     (ApplyTT @x3 @x5)))
                   :qid @query.22)))
                :qid @query.21)))))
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

; QUERY ID: (FStar.Math.Euclid.divide_antisym, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.divides a 0 ==> p pure_result) ==>
;     0 = 0 * a /\
;     (forall (pure_result: Prims.unit). (exists (x: Prims.int). 0 = x * a) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let divides_0’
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
      (HasType @x0 Prims.int)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(59,2-59,47)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(23,30-23,45); use=FStar.Math.Euclid.fst(59,2-59,47)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(23,30-23,45); use=FStar.Math.Euclid.fst(59,2-59,47)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(23,30-23,45); use=FStar.Math.Euclid.fst(59,2-59,47)
                (FStar.Math.Euclid.divides @x0 (BoxInt 0)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(59,2-59,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(59,2-59,47)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(59,2-59,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(59,2-59,47)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(59,2-59,47)
         (and
          ;; def=FStar.Math.Euclid.fst(59,35-59,44); use=FStar.Math.Euclid.fst(59,12-59,24)
          (or
           label_3
           ;; def=FStar.Math.Euclid.fst(59,35-59,44); use=FStar.Math.Euclid.fst(59,12-59,24)
           (= (BoxInt 0) (Prims.op_Star (BoxInt 0) @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(59,2-59,47)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.unit)
              ;; def=FStar.Classical.fsti(311,44-311,64); use=FStar.Math.Euclid.fst(59,12-59,24)
              (exists ((@x3 Term))
               (! (and
                 (HasType @x3 Prims.int)
                 ;; def=FStar.Math.Euclid.fst(59,35-59,44); use=FStar.Math.Euclid.fst(59,12-59,24)
                 (= (BoxInt 0) (Prims.op_Star @x3 @x0)))
                :qid @query.4)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(59,2-59,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(59,2-59,47)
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

; QUERY ID: (FStar.Math.Euclid.divides_0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.divides a 1 /\
;     (forall (pure_result: Prims.unit). a = 1 \/ a = -1 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let divides_1’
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
      (HasType @x0 Prims.int)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(25,40-25,53); use=FStar.Math.Euclid.fst(61,18-61,20)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(25,40-25,53); use=FStar.Math.Euclid.fst(61,18-61,20)
           (FStar.Math.Euclid.divides @x0 (BoxInt 1)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(61,18-61,20)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(25,64-25,79); use=FStar.Math.Euclid.fst(61,18-61,20)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(25,64-25,69); use=FStar.Math.Euclid.fst(61,18-61,20)
               (= @x0 (BoxInt 1))
               ;; def=FStar.Math.Euclid.fsti(25,73-25,79); use=FStar.Math.Euclid.fst(61,18-61,20)
               (= @x0 (BoxInt -1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(61,18-61,20)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(61,18-61,20)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(61,18-61,20)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(61,18-61,20)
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

; QUERY ID: (FStar.Math.Euclid.divides_1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_40a72ceee769f3ee956c40e6fdf9381a (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(64,12-64,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named refinement_kinding_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(64,12-64,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Euclid.fsti(11,41-11,50); use=FStar.Math.Euclid.fst(64,12-64,23)
      (= @x2 (Prims.op_Star @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named refinement_interpretation_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
; haseq for Tm_refine_40a72ceee769f3ee956c40e6fdf9381a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(64,12-64,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1))))
    :qid haseqTm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named haseqTm_refine_40a72ceee769f3ee956c40e6fdf9381a))

; x: int{b = x * a} -> Prims.GTot (squash (divides a (- b)))
(declare-fun Tm_arrow_052ab9ab54ab5f7356e8135325adea42 (Term Term) Term)
; kinding_Tm_arrow_052ab9ab54ab5f7356e8135325adea42
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(64,2-66,66)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_052ab9ab54ab5f7356e8135325adea42 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_052ab9ab54ab5f7356e8135325adea42 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_052ab9ab54ab5f7356e8135325adea42))
  :named kinding_Tm_arrow_052ab9ab54ab5f7356e8135325adea42))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(64,2-66,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_052ab9ab54ab5f7356e8135325adea42 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_052ab9ab54ab5f7356e8135325adea42 @x2 @x3)))
    :qid FStar.Math.Euclid_pre_typing_Tm_arrow_052ab9ab54ab5f7356e8135325adea42))
  :named FStar.Math.Euclid_pre_typing_Tm_arrow_052ab9ab54ab5f7356e8135325adea42))
; interpretation_Tm_arrow_052ab9ab54ab5f7356e8135325adea42
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(64,2-66,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_052ab9ab54ab5f7356e8135325adea42 @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(64,2-66,66)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x1 @x2))
         (HasType
          (ApplyTT @x0 @x3)
          (Prims.squash (FStar.Math.Euclid.divides @x2 (Prims.op_Minus @x1)))))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Math.Euclid_interpretation_Tm_arrow_052ab9ab54ab5f7356e8135325adea42.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_052ab9ab54ab5f7356e8135325adea42 @x1 @x2)))
    :qid FStar.Math.Euclid_interpretation_Tm_arrow_052ab9ab54ab5f7356e8135325adea42))
  :named FStar.Math.Euclid_interpretation_Tm_arrow_052ab9ab54ab5f7356e8135325adea42))
; Encoding query formula : forall (a: Prims.int) (b: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.divides a b /\
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.divides a (- b) ==> p pure_result) ==>
;     FStar.Math.Euclid.divides a b /\
;     (forall (any_result: Prims.unit) (any_result: Prims.squash (FStar.Math.Euclid.divides a b)).
;         (forall (q: x: Prims.int{b = x * a}).
;             (* - Could not prove post-condition *)
;             - b = (- q) * a /\
;             (forall (pure_result: Prims.unit).
;                 (exists (x: Prims.int). - b = x * a) ==> FStar.Math.Euclid.divides a (- b))) /\
;         (forall (any_result:
;             (x: Prims.int{b = x * a}
;                 -> Prims.GTot (Prims.squash (FStar.Math.Euclid.divides a (- b)))))
;             (pure_result: Prims.unit).
;             FStar.Math.Euclid.divides a (- b) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let divides_minus’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(28,12-28,25); use=FStar.Math.Euclid.fst(64,2-66,66)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(28,12-28,25); use=FStar.Math.Euclid.fst(64,2-66,66)
           (FStar.Math.Euclid.divides @x0 @x1))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(64,2-66,66)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(29,12-29,28); use=FStar.Math.Euclid.fst(64,2-66,66)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(29,12-29,28); use=FStar.Math.Euclid.fst(64,2-66,66)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(29,12-29,28); use=FStar.Math.Euclid.fst(64,2-66,66)
                (FStar.Math.Euclid.divides @x0 (Prims.op_Minus @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(64,2-66,66)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(64,2-66,66)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(64,2-66,66)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(64,2-66,66)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(64,2-66,66)
         (and
          ;; def=FStar.Math.Euclid.fst(65,18-65,33); use=FStar.Math.Euclid.fst(65,5-65,7)
          (or
           label_3
           ;; def=FStar.Math.Euclid.fst(65,18-65,33); use=FStar.Math.Euclid.fst(65,5-65,7)
           (Valid
            ;; def=FStar.Math.Euclid.fst(65,18-65,33); use=FStar.Math.Euclid.fst(65,5-65,7)
            (FStar.Math.Euclid.divides @x0 @x1)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(64,2-66,66)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 Prims.unit)
             ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(64,2-66,66)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 (Prims.squash (FStar.Math.Euclid.divides @x0 @x1)))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(64,2-66,66)
                (and
                 ;; def=FStar.Math.Euclid.fst(64,2-66,66); use=FStar.Math.Euclid.fst(64,2-66,66)
                 (forall ((@x5 Term))
                  (! (implies
                    (HasType @x5 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x1 @x0))
                    ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(66,24-66,36)
                    (and
                     ;; def=FStar.Math.Euclid.fst(66,48-66,59); use=FStar.Math.Euclid.fst(66,24-66,36)
                     (or
                      label_4
                      ;; def=FStar.Math.Euclid.fst(66,48-66,59); use=FStar.Math.Euclid.fst(66,24-66,36)
                      (= (Prims.op_Minus @x1) (Prims.op_Star (Prims.op_Minus @x5) @x0)))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(66,24-66,36)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.unit)
                         ;; def=FStar.Classical.fsti(311,44-311,64); use=FStar.Math.Euclid.fst(66,24-66,36)
                         (exists ((@x7 Term))
                          (! (and
                            (HasType @x7 Prims.int)
                            ;; def=FStar.Math.Euclid.fst(66,48-66,59); use=FStar.Math.Euclid.fst(66,24-66,36)
                            (= (Prims.op_Minus @x1) (Prims.op_Star @x7 @x0)))
                           :qid @query.7)))
                        ;; def=FStar.Math.Euclid.fst(64,24-64,42); use=FStar.Math.Euclid.fst(66,14-66,65)
                        (or
                         label_5
                         ;; def=FStar.Math.Euclid.fst(64,24-64,42); use=FStar.Math.Euclid.fst(66,14-66,65)
                         (Valid
                          ;; def=FStar.Math.Euclid.fst(64,24-64,42); use=FStar.Math.Euclid.fst(66,14-66,65)
                          (FStar.Math.Euclid.divides @x0 (Prims.op_Minus @x1)))))
                       :qid @query.6))))
                   :qid @query.5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(64,2-66,66)
                 (forall ((@x5 Term))
                  (! (implies
                    (HasType @x5 (Tm_arrow_052ab9ab54ab5f7356e8135325adea42 @x1 @x0))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(64,12-64,23)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.unit)
                        ;; def=FStar.Math.Euclid.fst(64,24-64,42); use=FStar.Math.Euclid.fst(64,12-64,23)
                        (Valid
                         ;; def=FStar.Math.Euclid.fst(64,24-64,42); use=FStar.Math.Euclid.fst(64,12-64,23)
                         (FStar.Math.Euclid.divides @x0 (Prims.op_Minus @x1))))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(64,12-64,23)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(64,12-64,23)
                        (ApplyTT @x2 @x6)))
                      :qid @query.9)))
                   :qid @query.8))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Math.Euclid.divides_minus, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_40a72ceee769f3ee956c40e6fdf9381a (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(69,12-69,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named refinement_kinding_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(69,12-69,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Euclid.fsti(11,41-11,50); use=FStar.Math.Euclid.fst(69,12-69,23)
      (= @x2 (Prims.op_Star @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named refinement_interpretation_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
; haseq for Tm_refine_40a72ceee769f3ee956c40e6fdf9381a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(69,12-69,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1))))
    :qid haseqTm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named haseqTm_refine_40a72ceee769f3ee956c40e6fdf9381a))

; x: int{b = x * a} -> Prims.GTot (squash (divides (- a) b))
(declare-fun Tm_arrow_28269747fe902800745b3242532ed850 (Term Term) Term)
; kinding_Tm_arrow_28269747fe902800745b3242532ed850
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(69,2-71,68)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_28269747fe902800745b3242532ed850 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_28269747fe902800745b3242532ed850 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_28269747fe902800745b3242532ed850))
  :named kinding_Tm_arrow_28269747fe902800745b3242532ed850))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(69,2-71,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_28269747fe902800745b3242532ed850 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_28269747fe902800745b3242532ed850 @x2 @x3)))
    :qid FStar.Math.Euclid_pre_typing_Tm_arrow_28269747fe902800745b3242532ed850))
  :named FStar.Math.Euclid_pre_typing_Tm_arrow_28269747fe902800745b3242532ed850))
; interpretation_Tm_arrow_28269747fe902800745b3242532ed850
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(69,2-71,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_28269747fe902800745b3242532ed850 @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(69,2-71,68)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x1 @x2))
         (HasType
          (ApplyTT @x0 @x3)
          (Prims.squash (FStar.Math.Euclid.divides (Prims.op_Minus @x2) @x1))))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Math.Euclid_interpretation_Tm_arrow_28269747fe902800745b3242532ed850.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_28269747fe902800745b3242532ed850 @x1 @x2)))
    :qid FStar.Math.Euclid_interpretation_Tm_arrow_28269747fe902800745b3242532ed850))
  :named FStar.Math.Euclid_interpretation_Tm_arrow_28269747fe902800745b3242532ed850))
; Encoding query formula : forall (a: Prims.int) (b: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.divides a b /\
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.divides (- a) b ==> p pure_result) ==>
;     FStar.Math.Euclid.divides a b /\
;     (forall (any_result: Prims.unit) (any_result: Prims.squash (FStar.Math.Euclid.divides a b)).
;         (forall (q: x: Prims.int{b = x * a}).
;             (* - Could not prove post-condition *)
;             b = (- q) * (- a) /\
;             (forall (pure_result: Prims.unit).
;                 (exists (x: Prims.int). b = x * (- a)) ==> FStar.Math.Euclid.divides (- a) b)) /\
;         (forall (any_result:
;             (x: Prims.int{b = x * a}
;                 -> Prims.GTot (Prims.squash (FStar.Math.Euclid.divides (- a) b))))
;             (pure_result: Prims.unit).
;             FStar.Math.Euclid.divides (- a) b ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let divides_opp’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(32,12-32,25); use=FStar.Math.Euclid.fst(69,2-71,68)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(32,12-32,25); use=FStar.Math.Euclid.fst(69,2-71,68)
           (FStar.Math.Euclid.divides @x0 @x1))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(69,2-71,68)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(33,11-33,27); use=FStar.Math.Euclid.fst(69,2-71,68)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(33,11-33,27); use=FStar.Math.Euclid.fst(69,2-71,68)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(33,11-33,27); use=FStar.Math.Euclid.fst(69,2-71,68)
                (FStar.Math.Euclid.divides (Prims.op_Minus @x0) @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(69,2-71,68)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(69,2-71,68)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(69,2-71,68)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(69,2-71,68)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(69,2-71,68)
         (and
          ;; def=FStar.Math.Euclid.fst(70,18-70,33); use=FStar.Math.Euclid.fst(70,5-70,7)
          (or
           label_3
           ;; def=FStar.Math.Euclid.fst(70,18-70,33); use=FStar.Math.Euclid.fst(70,5-70,7)
           (Valid
            ;; def=FStar.Math.Euclid.fst(70,18-70,33); use=FStar.Math.Euclid.fst(70,5-70,7)
            (FStar.Math.Euclid.divides @x0 @x1)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(69,2-71,68)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 Prims.unit)
             ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(69,2-71,68)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 (Prims.squash (FStar.Math.Euclid.divides @x0 @x1)))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(69,2-71,68)
                (and
                 ;; def=FStar.Math.Euclid.fst(69,2-71,68); use=FStar.Math.Euclid.fst(69,2-71,68)
                 (forall ((@x5 Term))
                  (! (implies
                    (HasType @x5 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x1 @x0))
                    ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(71,24-71,36)
                    (and
                     ;; def=FStar.Math.Euclid.fst(71,48-71,61); use=FStar.Math.Euclid.fst(71,24-71,36)
                     (or
                      label_4
                      ;; def=FStar.Math.Euclid.fst(71,48-71,61); use=FStar.Math.Euclid.fst(71,24-71,36)
                      (= @x1 (Prims.op_Star (Prims.op_Minus @x5) (Prims.op_Minus @x0))))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(71,24-71,36)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.unit)
                         ;; def=FStar.Classical.fsti(311,44-311,64); use=FStar.Math.Euclid.fst(71,24-71,36)
                         (exists ((@x7 Term))
                          (! (and
                            (HasType @x7 Prims.int)
                            ;; def=FStar.Math.Euclid.fst(71,48-71,61); use=FStar.Math.Euclid.fst(71,24-71,36)
                            (= @x1 (Prims.op_Star @x7 (Prims.op_Minus @x0))))
                           :qid @query.7)))
                        ;; def=FStar.Math.Euclid.fst(69,24-69,42); use=FStar.Math.Euclid.fst(71,14-71,67)
                        (or
                         label_5
                         ;; def=FStar.Math.Euclid.fst(69,24-69,42); use=FStar.Math.Euclid.fst(71,14-71,67)
                         (Valid
                          ;; def=FStar.Math.Euclid.fst(69,24-69,42); use=FStar.Math.Euclid.fst(71,14-71,67)
                          (FStar.Math.Euclid.divides (Prims.op_Minus @x0) @x1))))
                       :qid @query.6))))
                   :qid @query.5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(69,2-71,68)
                 (forall ((@x5 Term))
                  (! (implies
                    (HasType @x5 (Tm_arrow_28269747fe902800745b3242532ed850 @x1 @x0))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(69,12-69,23)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.unit)
                        ;; def=FStar.Math.Euclid.fst(69,24-69,42); use=FStar.Math.Euclid.fst(69,12-69,23)
                        (Valid
                         ;; def=FStar.Math.Euclid.fst(69,24-69,42); use=FStar.Math.Euclid.fst(69,12-69,23)
                         (FStar.Math.Euclid.divides (Prims.op_Minus @x0) @x1)))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(69,12-69,23)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(69,12-69,23)
                        (ApplyTT @x2 @x6)))
                      :qid @query.9)))
                   :qid @query.8))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Math.Euclid.divides_opp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Addition (Term Term) Term)
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a19e897ac83def52785a39947a914082 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Euclid.fst(74,60-74,83); use=FStar.Math.Euclid.fst(74,2-80,69)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a19e897ac83def52785a39947a914082))
  :named refinement_kinding_Tm_refine_a19e897ac83def52785a39947a914082))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Euclid.fst(74,60-74,83); use=FStar.Math.Euclid.fst(74,2-80,69)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a19e897ac83def52785a39947a914082 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Math.Euclid.fst(74,60-74,83); use=FStar.Math.Euclid.fst(74,2-80,69)
      (exists ((@x4 Term))
       (! (and
         (HasType @x4 Prims.int)
         ;; def=FStar.Math.Euclid.fst(74,72-74,82); use=FStar.Math.Euclid.fst(74,2-80,69)
         (= @x2 (Prims.op_Star @x4 @x3)))
        :qid refinement_interpretation_Tm_refine_a19e897ac83def52785a39947a914082.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a19e897ac83def52785a39947a914082 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a19e897ac83def52785a39947a914082))
  :named refinement_interpretation_Tm_refine_a19e897ac83def52785a39947a914082))
; haseq for Tm_refine_a19e897ac83def52785a39947a914082
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Euclid.fst(74,60-74,83); use=FStar.Math.Euclid.fst(74,2-80,69)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x1))))
    :qid haseqTm_refine_a19e897ac83def52785a39947a914082))
  :named haseqTm_refine_a19e897ac83def52785a39947a914082))
(declare-fun Tm_refine_40a72ceee769f3ee956c40e6fdf9381a (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(74,12-74,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named refinement_kinding_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(74,12-74,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Euclid.fst(74,72-74,82); use=FStar.Math.Euclid.fst(74,12-74,23)
      (= @x2 (Prims.op_Star @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named refinement_interpretation_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
; haseq for Tm_refine_40a72ceee769f3ee956c40e6fdf9381a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(74,12-74,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1))))
    :qid haseqTm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named haseqTm_refine_40a72ceee769f3ee956c40e6fdf9381a))



; x: int{a = x * d} -> Prims.GTot (squash (divides d (a + b)))
(declare-fun Tm_arrow_5f68357902c6315fa56da9fad52669c0 (Term Term Term) Term)
; kinding_Tm_arrow_5f68357902c6315fa56da9fad52669c0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(74,2-80,69)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_5f68357902c6315fa56da9fad52669c0 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_5f68357902c6315fa56da9fad52669c0 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_5f68357902c6315fa56da9fad52669c0))
  :named kinding_Tm_arrow_5f68357902c6315fa56da9fad52669c0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(74,2-80,69)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5f68357902c6315fa56da9fad52669c0 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5f68357902c6315fa56da9fad52669c0 @x2 @x3 @x4)))
    :qid FStar.Math.Euclid_pre_typing_Tm_arrow_5f68357902c6315fa56da9fad52669c0))
  :named FStar.Math.Euclid_pre_typing_Tm_arrow_5f68357902c6315fa56da9fad52669c0))
; interpretation_Tm_arrow_5f68357902c6315fa56da9fad52669c0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(74,2-80,69)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5f68357902c6315fa56da9fad52669c0 @x1 @x2 @x3))
     (and
      ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(74,2-80,69)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x1 @x2))
         (HasType
          (ApplyTT @x0 @x4)
          (Prims.squash (FStar.Math.Euclid.divides @x2 (Prims.op_Addition @x1 @x3)))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Math.Euclid_interpretation_Tm_arrow_5f68357902c6315fa56da9fad52669c0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5f68357902c6315fa56da9fad52669c0 @x1 @x2 @x3)))
    :qid FStar.Math.Euclid_interpretation_Tm_arrow_5f68357902c6315fa56da9fad52669c0))
  :named FStar.Math.Euclid_interpretation_Tm_arrow_5f68357902c6315fa56da9fad52669c0))
; Encoding query formula : forall (a: Prims.int) (b: Prims.int) (d: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.divides d a /\ FStar.Math.Euclid.divides d b /\
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.divides d (a + b) ==> p pure_result) ==>
;     (exists (q1: Prims.int). a = q1 * d) /\
;     (forall (any_result: Prims.unit)
;         (any_result: Prims.squash (exists (q1: Prims.int). a = q1 * d)).
;         (forall (q1: x: Prims.int{a = x * d}).
;             (* - Could not prove post-condition *)
;             (exists (q2: Prims.int). b = q2 * d) /\
;             (forall (any_result: Prims.unit)
;                 (any_result: Prims.squash (exists (q2: Prims.int). b = q2 * d))
;                 (q2: x: Prims.int{b = x * d}).
;                 (* - Could not prove post-condition *)
;                 a + b = q1 * d + q2 * d /\
;                 (forall (pure_result: Prims.unit).
;                     a + b = q1 * d + q2 * d ==>
;                     (forall (pure_result: Prims.unit).
;                         (q1 + q2) * d = q1 * d + q2 * d ==>
;                         a + b = (q1 + q2) * d /\
;                         (forall (pure_result: Prims.unit).
;                             (exists (x: Prims.int). a + b = x * d) ==>
;                             FStar.Math.Euclid.divides d (a + b)))))) /\
;         (forall (any_result:
;             (x: Prims.int{a = x * d}
;                 -> Prims.GTot (Prims.squash (FStar.Math.Euclid.divides d (a + b)))))
;             (pure_result: Prims.unit).
;             FStar.Math.Euclid.divides d (a + b) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let divides_plus’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int) (HasType @x2 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(36,12-36,25); use=FStar.Math.Euclid.fst(74,2-80,69)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(36,12-36,25); use=FStar.Math.Euclid.fst(74,2-80,69)
           (FStar.Math.Euclid.divides @x2 @x0))
          ;; def=FStar.Math.Euclid.fsti(36,29-36,42); use=FStar.Math.Euclid.fst(74,2-80,69)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(36,29-36,42); use=FStar.Math.Euclid.fst(74,2-80,69)
           (FStar.Math.Euclid.divides @x2 @x1))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(74,2-80,69)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(37,12-37,31); use=FStar.Math.Euclid.fst(74,2-80,69)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(37,12-37,31); use=FStar.Math.Euclid.fst(74,2-80,69)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(37,12-37,31); use=FStar.Math.Euclid.fst(74,2-80,69)
                (FStar.Math.Euclid.divides @x2 (Prims.op_Addition @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(74,2-80,69)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(74,2-80,69)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(74,2-80,69)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(74,2-80,69)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(74,2-80,69)
         (and
          ;; def=FStar.Math.Euclid.fst(74,60-74,83); use=FStar.Math.Euclid.fst(74,47-74,49)
          (or
           label_3
           ;; def=FStar.Math.Euclid.fst(74,60-74,83); use=FStar.Math.Euclid.fst(74,47-74,49)
           (exists ((@x4 Term))
            (! (and
              (HasType @x4 Prims.int)
              ;; def=FStar.Math.Euclid.fst(74,72-74,82); use=FStar.Math.Euclid.fst(74,47-74,49)
              (= @x0 (Prims.op_Star @x4 @x2)))
             :qid @query.3)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(74,2-80,69)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 Prims.unit)
             ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(74,2-80,69)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 (Tm_refine_a19e897ac83def52785a39947a914082 @x0 @x2))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(74,2-80,69)
                (and
                 ;; def=FStar.Math.Euclid.fst(74,2-80,69); use=FStar.Math.Euclid.fst(74,2-80,69)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x2))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(76,6-80,68)
                    (and
                     ;; def=FStar.Math.Euclid.fst(76,64-76,87); use=FStar.Math.Euclid.fst(76,51-76,53)
                     (or
                      label_4
                      ;; def=FStar.Math.Euclid.fst(76,64-76,87); use=FStar.Math.Euclid.fst(76,51-76,53)
                      (exists ((@x7 Term))
                       (! (and
                         (HasType @x7 Prims.int)
                         ;; def=FStar.Math.Euclid.fst(76,76-76,86); use=FStar.Math.Euclid.fst(76,51-76,53)
                         (= @x1 (Prims.op_Star @x7 @x2)))
                        :qid @query.7)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(76,6-80,68)
                     (forall ((@x7 Term))
                      (! (implies
                        (HasType @x7 Prims.unit)
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(76,6-80,68)
                        (forall ((@x8 Term))
                         (! (implies
                           (HasType @x8 (Tm_refine_a19e897ac83def52785a39947a914082 @x1 @x2))
                           ;; def=FStar.Math.Euclid.fst(76,6-80,68); use=FStar.Math.Euclid.fst(76,6-80,68)
                           (forall ((@x9 Term))
                            (! (implies
                              (HasType @x9 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x1 @x2))
                              ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(78,10-78,16)
                              (and
                               ;; def=FStar.Math.Euclid.fst(78,17-78,42); use=FStar.Math.Euclid.fst(78,10-78,16)
                               (or
                                label_5
                                ;; def=FStar.Math.Euclid.fst(78,17-78,42); use=FStar.Math.Euclid.fst(78,10-78,16)
                                (=
                                 (Prims.op_Addition @x0 @x1)
                                 (Prims.op_Addition (Prims.op_Star @x6 @x2) (Prims.op_Star @x9 @x2))))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(78,10-78,16)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.unit)
                                   ;; def=FStar.Math.Euclid.fst(78,17-78,42); use=FStar.Math.Euclid.fst(78,10-78,16)
                                   (=
                                    (Prims.op_Addition @x0 @x1)
                                    (Prims.op_Addition
                                     (Prims.op_Star @x6 @x2)
                                     (Prims.op_Star @x9 @x2))))
                                  ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(79,10-79,33)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 Prims.unit)
                                      ;; def=FStar.Math.Lemmas.fsti(53,2-53,31); use=FStar.Math.Euclid.fst(79,10-79,33)
                                      (=
                                       (Prims.op_Star (Prims.op_Addition @x6 @x9) @x2)
                                       (Prims.op_Addition
                                        (Prims.op_Star @x6 @x2)
                                        (Prims.op_Star @x9 @x2))))
                                     ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(80,20-80,32)
                                     (and
                                      ;; def=FStar.Math.Euclid.fst(80,43-80,56); use=FStar.Math.Euclid.fst(80,20-80,32)
                                      (or
                                       label_6
                                       ;; def=FStar.Math.Euclid.fst(80,43-80,56); use=FStar.Math.Euclid.fst(80,20-80,32)
                                       (=
                                        (Prims.op_Addition @x0 @x1)
                                        (Prims.op_Star (Prims.op_Addition @x6 @x9) @x2)))
                                      ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(80,20-80,32)
                                      (forall ((@x12 Term))
                                       (! (implies
                                         (and
                                          (HasType @x12 Prims.unit)
                                          ;; def=FStar.Classical.fsti(311,44-311,64); use=FStar.Math.Euclid.fst(80,20-80,32)
                                          (exists ((@x13 Term))
                                           (! (and
                                             (HasType @x13 Prims.int)
                                             ;; def=FStar.Math.Euclid.fst(80,43-80,56); use=FStar.Math.Euclid.fst(80,20-80,32)
                                             (= (Prims.op_Addition @x0 @x1) (Prims.op_Star @x13 @x2)))
                                            :qid @query.14)))
                                         ;; def=FStar.Math.Euclid.fst(76,28-76,49); use=FStar.Math.Euclid.fst(80,10-80,67)
                                         (or
                                          label_7
                                          ;; def=FStar.Math.Euclid.fst(76,28-76,49); use=FStar.Math.Euclid.fst(80,10-80,67)
                                          (Valid
                                           ;; def=FStar.Math.Euclid.fst(76,28-76,49); use=FStar.Math.Euclid.fst(80,10-80,67)
                                           (FStar.Math.Euclid.divides
                                            @x2
                                            (Prims.op_Addition @x0 @x1)))))
                                        :qid @query.13))))
                                    :qid @query.12)))
                                 :qid @query.11))))
                             :qid @query.10)))
                          :qid @query.9)))
                       :qid @query.8))))
                   :qid @query.6))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(74,2-80,69)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Tm_arrow_5f68357902c6315fa56da9fad52669c0 @x0 @x2 @x1))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(74,12-74,23)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.unit)
                        ;; def=FStar.Math.Euclid.fst(74,24-74,45); use=FStar.Math.Euclid.fst(74,12-74,23)
                        (Valid
                         ;; def=FStar.Math.Euclid.fst(74,24-74,45); use=FStar.Math.Euclid.fst(74,12-74,23)
                         (FStar.Math.Euclid.divides @x2 (Prims.op_Addition @x0 @x1))))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(74,12-74,23)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(74,12-74,23)
                        (ApplyTT @x3 @x7)))
                      :qid @query.16)))
                   :qid @query.15))))
               :qid @query.5)))
            :qid @query.4))))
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

; QUERY ID: (FStar.Math.Euclid.divides_plus, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Subtraction (Term Term) Term)
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
; free var typing
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Subtraction @x0 @x1) Prims.int))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid typing_Prims.op_Subtraction))
  :named typing_Prims.op_Subtraction))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (b: Prims.int) (d: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.divides d a /\ FStar.Math.Euclid.divides d b /\
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.divides d (a - b) ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: Prims.int) (y: Prims.int).
;             FStar.Math.Euclid.divides x y ==> FStar.Math.Euclid.divides x (- y)) ==>
;         FStar.Math.Euclid.divides d a /\ FStar.Math.Euclid.divides d (- b) /\
;         (forall (pure_result: Prims.unit). FStar.Math.Euclid.divides d (a + - b) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let divides_sub’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int) (HasType @x2 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(40,12-40,25); use=FStar.Math.Euclid.fst(83,2-84,23)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(40,12-40,25); use=FStar.Math.Euclid.fst(83,2-84,23)
           (FStar.Math.Euclid.divides @x2 @x0))
          ;; def=FStar.Math.Euclid.fsti(40,29-40,42); use=FStar.Math.Euclid.fst(83,2-84,23)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(40,29-40,42); use=FStar.Math.Euclid.fst(83,2-84,23)
           (FStar.Math.Euclid.divides @x2 @x1))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(83,2-84,23)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(41,12-41,31); use=FStar.Math.Euclid.fst(83,2-84,23)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(41,12-41,31); use=FStar.Math.Euclid.fst(83,2-84,23)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(41,12-41,31); use=FStar.Math.Euclid.fst(83,2-84,23)
                (FStar.Math.Euclid.divides @x2 (Prims.op_Subtraction @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(83,2-84,23)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(83,2-84,23)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(83,2-84,23)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(83,2-84,23)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(83,12-83,26)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.Classical.fsti(233,12-233,43); use=FStar.Math.Euclid.fst(83,12-83,26)
             (forall ((@x5 Term) (@x6 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.int)
                 (HasType @x6 Prims.int)
                 ;; def=FStar.Classical.fsti(62,13-62,18); use=FStar.Math.Euclid.fst(83,12-83,26)
                 (Valid
                  ;; def=FStar.Classical.fsti(62,13-62,18); use=FStar.Math.Euclid.fst(83,12-83,26)
                  (FStar.Math.Euclid.divides @x5 @x6)))
                ;; def=FStar.Math.Euclid.fsti(29,12-29,28); use=FStar.Math.Euclid.fst(83,12-83,26)
                (Valid
                 ;; def=FStar.Math.Euclid.fsti(29,12-29,28); use=FStar.Math.Euclid.fst(83,12-83,26)
                 (FStar.Math.Euclid.divides @x5 (Prims.op_Minus @x6))))
               :qid @query.4)))
            ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(84,2-84,14)
            (and
             ;; def=FStar.Math.Euclid.fsti(36,12-36,25); use=FStar.Math.Euclid.fst(84,2-84,14)
             (or
              label_3
              ;; def=FStar.Math.Euclid.fsti(36,12-36,25); use=FStar.Math.Euclid.fst(84,2-84,14)
              (Valid
               ;; def=FStar.Math.Euclid.fsti(36,12-36,25); use=FStar.Math.Euclid.fst(84,2-84,14)
               (FStar.Math.Euclid.divides @x2 @x0)))
             ;; def=FStar.Math.Euclid.fsti(36,29-36,42); use=FStar.Math.Euclid.fst(84,2-84,14)
             (or
              label_4
              ;; def=FStar.Math.Euclid.fsti(36,29-36,42); use=FStar.Math.Euclid.fst(84,2-84,14)
              (Valid
               ;; def=FStar.Math.Euclid.fsti(36,29-36,42); use=FStar.Math.Euclid.fst(84,2-84,14)
               (FStar.Math.Euclid.divides @x2 (Prims.op_Minus @x1))))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(84,2-84,14)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.unit)
                 ;; def=FStar.Math.Euclid.fsti(37,12-37,31); use=FStar.Math.Euclid.fst(84,2-84,14)
                 (Valid
                  ;; def=FStar.Math.Euclid.fsti(37,12-37,31); use=FStar.Math.Euclid.fst(84,2-84,14)
                  (FStar.Math.Euclid.divides @x2 (Prims.op_Addition @x0 (Prims.op_Minus @x1)))))
                ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(84,2-84,14)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(84,2-84,14)
                 (ApplyTT @x3 @x5)))
               :qid @query.5))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Math.Euclid.divides_sub, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_40a72ceee769f3ee956c40e6fdf9381a (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(87,12-87,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named refinement_kinding_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(87,12-87,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Euclid.fsti(11,41-11,50); use=FStar.Math.Euclid.fst(87,12-87,23)
      (= @x2 (Prims.op_Star @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named refinement_interpretation_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
; haseq for Tm_refine_40a72ceee769f3ee956c40e6fdf9381a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(87,12-87,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1))))
    :qid haseqTm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named haseqTm_refine_40a72ceee769f3ee956c40e6fdf9381a))

; x: int{b = x * d} -> Prims.GTot (squash (divides d (a * b)))
(declare-fun Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8 (Term Term Term) Term)
; kinding_Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(87,2-90,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8))
  :named kinding_Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(87,2-90,62)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8 @x2 @x3 @x4)))
    :qid FStar.Math.Euclid_pre_typing_Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8))
  :named FStar.Math.Euclid_pre_typing_Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8))
; interpretation_Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(87,2-90,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8 @x1 @x2 @x3))
     (and
      ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(87,2-90,62)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x1 @x2))
         (HasType
          (ApplyTT @x0 @x4)
          (Prims.squash (FStar.Math.Euclid.divides @x2 (Prims.op_Star @x3 @x1)))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Math.Euclid_interpretation_Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8 @x1 @x2 @x3)))
    :qid FStar.Math.Euclid_interpretation_Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8))
  :named FStar.Math.Euclid_interpretation_Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8))
; Encoding query formula : forall (a: Prims.int) (b: Prims.int) (d: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.divides d b /\
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.divides d (a * b) ==> p pure_result) ==>
;     FStar.Math.Euclid.divides d b /\
;     (forall (any_result: Prims.unit) (any_result: Prims.squash (FStar.Math.Euclid.divides d b)).
;         (forall (q: x: Prims.int{b = x * d}).
;             (* - Could not prove post-condition *)
;             forall (pure_result: Prims.unit).
;               a * q * d = a * (q * d) ==>
;               a * b = a * q * d /\
;               (forall (pure_result: Prims.unit).
;                   (exists (x: Prims.int). a * b = x * d) ==> FStar.Math.Euclid.divides d (a * b))) /\
;         (forall (any_result:
;             (x: Prims.int{b = x * d}
;                 -> Prims.GTot (Prims.squash (FStar.Math.Euclid.divides d (a * b)))))
;             (pure_result: Prims.unit).
;             FStar.Math.Euclid.divides d (a * b) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let divides_mult_right’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int) (HasType @x2 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(44,12-44,25); use=FStar.Math.Euclid.fst(87,2-90,62)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(44,12-44,25); use=FStar.Math.Euclid.fst(87,2-90,62)
           (FStar.Math.Euclid.divides @x2 @x1))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(87,2-90,62)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(45,12-45,31); use=FStar.Math.Euclid.fst(87,2-90,62)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(45,12-45,31); use=FStar.Math.Euclid.fst(87,2-90,62)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(45,12-45,31); use=FStar.Math.Euclid.fst(87,2-90,62)
                (FStar.Math.Euclid.divides @x2 (Prims.op_Star @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(87,2-90,62)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(87,2-90,62)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(87,2-90,62)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(87,2-90,62)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(87,2-90,62)
         (and
          ;; def=FStar.Math.Euclid.fst(87,60-87,75); use=FStar.Math.Euclid.fst(87,47-87,49)
          (or
           label_3
           ;; def=FStar.Math.Euclid.fst(87,60-87,75); use=FStar.Math.Euclid.fst(87,47-87,49)
           (Valid
            ;; def=FStar.Math.Euclid.fst(87,60-87,75); use=FStar.Math.Euclid.fst(87,47-87,49)
            (FStar.Math.Euclid.divides @x2 @x1)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(87,2-90,62)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 Prims.unit)
             ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(87,2-90,62)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 (Prims.squash (FStar.Math.Euclid.divides @x2 @x1)))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(87,2-90,62)
                (and
                 ;; def=FStar.Math.Euclid.fst(87,2-90,62); use=FStar.Math.Euclid.fst(87,2-90,62)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x1 @x2))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(89,6-89,21)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.unit)
                        ;; def=FStar.Math.Lemmas.fsti(66,2-66,27); use=FStar.Math.Euclid.fst(89,6-89,21)
                        (=
                         (Prims.op_Star (Prims.op_Star @x0 @x6) @x2)
                         (Prims.op_Star @x0 (Prims.op_Star @x6 @x2))))
                       ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(90,16-90,28)
                       (and
                        ;; def=FStar.Math.Euclid.fst(90,39-90,52); use=FStar.Math.Euclid.fst(90,16-90,28)
                        (or
                         label_4
                         ;; def=FStar.Math.Euclid.fst(90,39-90,52); use=FStar.Math.Euclid.fst(90,16-90,28)
                         (= (Prims.op_Star @x0 @x1) (Prims.op_Star (Prims.op_Star @x0 @x6) @x2)))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(90,16-90,28)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Prims.unit)
                            ;; def=FStar.Classical.fsti(311,44-311,64); use=FStar.Math.Euclid.fst(90,16-90,28)
                            (exists ((@x9 Term))
                             (! (and
                               (HasType @x9 Prims.int)
                               ;; def=FStar.Math.Euclid.fst(90,39-90,52); use=FStar.Math.Euclid.fst(90,16-90,28)
                               (= (Prims.op_Star @x0 @x1) (Prims.op_Star @x9 @x2)))
                              :qid @query.8)))
                           ;; def=FStar.Math.Euclid.fst(87,24-87,45); use=FStar.Math.Euclid.fst(90,6-90,61)
                           (or
                            label_5
                            ;; def=FStar.Math.Euclid.fst(87,24-87,45); use=FStar.Math.Euclid.fst(90,6-90,61)
                            (Valid
                             ;; def=FStar.Math.Euclid.fst(87,24-87,45); use=FStar.Math.Euclid.fst(90,6-90,61)
                             (FStar.Math.Euclid.divides @x2 (Prims.op_Star @x0 @x1)))))
                          :qid @query.7))))
                      :qid @query.6)))
                   :qid @query.5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(87,2-90,62)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Tm_arrow_f945bdd84e440cdf480c7a0309fdcbd8 @x1 @x2 @x0))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(87,12-87,23)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.unit)
                        ;; def=FStar.Math.Euclid.fst(87,24-87,45); use=FStar.Math.Euclid.fst(87,12-87,23)
                        (Valid
                         ;; def=FStar.Math.Euclid.fst(87,24-87,45); use=FStar.Math.Euclid.fst(87,12-87,23)
                         (FStar.Math.Euclid.divides @x2 (Prims.op_Star @x0 @x1))))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(87,12-87,23)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(87,12-87,23)
                        (ApplyTT @x3 @x7)))
                      :qid @query.10)))
                   :qid @query.9))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Math.Euclid.divides_mult_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
; function token typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Division @x0 @x1) (BoxInt (div (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid primitive_Prims.op_Division))
  :named primitive_Prims.op_Division))
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Modulus @x0 @x1) (BoxInt (mod (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid primitive_Prims.op_Modulus))
  :named primitive_Prims.op_Modulus))
; refinement_interpretation
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! ;; def=Prims.fst(648,15-648,29); use=Prims.fst(648,15-648,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(648,22-648,28); use=Prims.fst(648,22-648,28)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
    :qid refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
  :named refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; free var typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
; free var typing
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Division @x0 @x1) Prims.int))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid typing_Prims.op_Division))
  :named typing_Prims.op_Division))
; free var typing
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Modulus @x0 @x1) Prims.int))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid typing_Prims.op_Modulus))
  :named typing_Prims.op_Modulus))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (b: Prims.nonzero).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     a % b = 0 /\ (forall (pure_result: Prims.unit). FStar.Math.Euclid.divides b a ==> p pure_result) ==>
;     a = a / b * b /\
;     (forall (pure_result: Prims.unit). (exists (x: Prims.int). a = x * b) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mod_divides’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(59,54-59,63); use=FStar.Math.Euclid.fst(97,2-97,53)
          (= (Prims.op_Modulus @x0 @x1) (BoxInt 0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(97,2-97,53)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(59,74-59,87); use=FStar.Math.Euclid.fst(97,2-97,53)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(59,74-59,87); use=FStar.Math.Euclid.fst(97,2-97,53)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(59,74-59,87); use=FStar.Math.Euclid.fst(97,2-97,53)
                (FStar.Math.Euclid.divides @x1 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(97,2-97,53)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(97,2-97,53)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(97,2-97,53)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(97,2-97,53)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(97,2-97,53)
         (and
          ;; def=FStar.Math.Euclid.fst(97,35-97,44); use=FStar.Math.Euclid.fst(97,12-97,24)
          (or
           label_3
           ;; def=FStar.Math.Euclid.fst(97,35-97,44); use=FStar.Math.Euclid.fst(97,12-97,24)
           (= @x0 (Prims.op_Star (Prims.op_Division @x0 @x1) @x1)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(97,2-97,53)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.Classical.fsti(311,44-311,64); use=FStar.Math.Euclid.fst(97,12-97,24)
              (exists ((@x4 Term))
               (! (and
                 (HasType @x4 Prims.int)
                 ;; def=FStar.Math.Euclid.fst(97,35-97,44); use=FStar.Math.Euclid.fst(97,12-97,24)
                 (= @x0 (Prims.op_Star @x4 @x1)))
                :qid @query.4)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(97,2-97,53)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(97,2-97,53)
              (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.Math.Euclid.mod_divides, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_40a72ceee769f3ee956c40e6fdf9381a (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(100,12-100,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named refinement_kinding_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(100,12-100,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Euclid.fsti(11,41-11,50); use=FStar.Math.Euclid.fst(100,12-100,23)
      (= @x2 (Prims.op_Star @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named refinement_interpretation_Tm_refine_40a72ceee769f3ee956c40e6fdf9381a))
; haseq for Tm_refine_40a72ceee769f3ee956c40e6fdf9381a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(345,11-345,20); use=FStar.Math.Euclid.fst(100,12-100,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1))))
    :qid haseqTm_refine_40a72ceee769f3ee956c40e6fdf9381a))
  :named haseqTm_refine_40a72ceee769f3ee956c40e6fdf9381a))

; x: int{a = x * b} -> Prims.GTot (squash (a % b = 0))
(declare-fun Tm_arrow_6621631904dee57465635fe94a0757f1 (Term Term) Term)
; kinding_Tm_arrow_6621631904dee57465635fe94a0757f1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(100,2-101,33)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_6621631904dee57465635fe94a0757f1 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_6621631904dee57465635fe94a0757f1 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_6621631904dee57465635fe94a0757f1))
  :named kinding_Tm_arrow_6621631904dee57465635fe94a0757f1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(100,2-101,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6621631904dee57465635fe94a0757f1 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6621631904dee57465635fe94a0757f1 @x2 @x3)))
    :qid FStar.Math.Euclid_pre_typing_Tm_arrow_6621631904dee57465635fe94a0757f1))
  :named FStar.Math.Euclid_pre_typing_Tm_arrow_6621631904dee57465635fe94a0757f1))
; interpretation_Tm_arrow_6621631904dee57465635fe94a0757f1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(100,2-101,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6621631904dee57465635fe94a0757f1 @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Math.Euclid.fst(100,2-101,33)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x1 @x2))
         (HasType
          (ApplyTT @x0 @x3)
          (Prims.squash
           (Prims.b2t (Prims.op_Equality Prims.int (Prims.op_Modulus @x1 @x2) (BoxInt 0))))))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Math.Euclid_interpretation_Tm_arrow_6621631904dee57465635fe94a0757f1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6621631904dee57465635fe94a0757f1 @x1 @x2)))
    :qid FStar.Math.Euclid_interpretation_Tm_arrow_6621631904dee57465635fe94a0757f1))
  :named FStar.Math.Euclid_interpretation_Tm_arrow_6621631904dee57465635fe94a0757f1))
; Encoding query formula : forall (a: Prims.int) (b: Prims.nonzero).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.divides b a /\ (forall (pure_result: Prims.unit). a % b = 0 ==> p pure_result) ==>
;     FStar.Math.Euclid.divides b a /\
;     (forall (any_result: Prims.unit) (any_result: Prims.squash (FStar.Math.Euclid.divides b a)).
;         (forall (q: x: Prims.int{a = x * b}).
;             (* - Could not prove post-condition *)
;             forall (pure_result: Prims.unit). q * b / b == q ==> a % b = 0) /\
;         (forall (any_result: (x: Prims.int{a = x * b} -> Prims.GTot (Prims.squash (a % b = 0))))
;             (pure_result: Prims.unit).
;             a % b = 0 ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let divides_mod’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(61,54-61,67); use=FStar.Math.Euclid.fst(100,2-101,33)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(61,54-61,67); use=FStar.Math.Euclid.fst(100,2-101,33)
           (FStar.Math.Euclid.divides @x1 @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(100,2-101,33)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(61,78-61,87); use=FStar.Math.Euclid.fst(100,2-101,33)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(61,78-61,87); use=FStar.Math.Euclid.fst(100,2-101,33)
               (= (Prims.op_Modulus @x0 @x1) (BoxInt 0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(100,2-101,33)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(100,2-101,33)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(100,2-101,33)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(100,2-101,33)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(100,2-101,33)
         (and
          ;; def=FStar.Math.Euclid.fst(100,50-100,65); use=FStar.Math.Euclid.fst(100,37-100,39)
          (or
           label_3
           ;; def=FStar.Math.Euclid.fst(100,50-100,65); use=FStar.Math.Euclid.fst(100,37-100,39)
           (Valid
            ;; def=FStar.Math.Euclid.fst(100,50-100,65); use=FStar.Math.Euclid.fst(100,37-100,39)
            (FStar.Math.Euclid.divides @x1 @x0)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(100,2-101,33)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 Prims.unit)
             ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(100,2-101,33)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 (Prims.squash (FStar.Math.Euclid.divides @x1 @x0)))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Euclid.fst(100,2-101,33)
                (and
                 ;; def=FStar.Math.Euclid.fst(100,2-101,33); use=FStar.Math.Euclid.fst(100,2-101,33)
                 (forall ((@x5 Term))
                  (! (implies
                    (HasType @x5 (Tm_refine_40a72ceee769f3ee956c40e6fdf9381a @x0 @x1))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(101,14-101,28)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.unit)
                        ;; def=FStar.Math.Lemmas.fsti(209,47-209,65); use=FStar.Math.Euclid.fst(101,14-101,28)
                        (= (Prims.op_Division (Prims.op_Star @x5 @x1) @x1) @x5))
                       ;; def=FStar.Math.Euclid.fst(100,24-100,35); use=FStar.Math.Euclid.fst(101,14-101,32)
                       (or
                        label_4
                        ;; def=FStar.Math.Euclid.fst(100,24-100,35); use=FStar.Math.Euclid.fst(101,14-101,32)
                        (= (Prims.op_Modulus @x0 @x1) (BoxInt 0))))
                      :qid @query.6)))
                   :qid @query.5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Euclid.fst(100,2-101,33)
                 (forall ((@x5 Term))
                  (! (implies
                    (HasType @x5 (Tm_arrow_6621631904dee57465635fe94a0757f1 @x0 @x1))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(100,12-100,23)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.unit)
                        ;; def=FStar.Math.Euclid.fst(100,24-100,35); use=FStar.Math.Euclid.fst(100,12-100,23)
                        (= (Prims.op_Modulus @x0 @x1) (BoxInt 0)))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(100,12-100,23)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(100,12-100,23)
                        (ApplyTT @x2 @x6)))
                      :qid @query.8)))
                   :qid @query.7))))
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

; QUERY ID: (FStar.Math.Euclid.divides_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Math.Euclid.is_gcd (Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16 (Term Term Term) Term)
; Equation for FStar.Math.Euclid.is_gcd
;;; Fact-ids: Name FStar.Math.Euclid.is_gcd; Namespace FStar.Math.Euclid
(assert
 (! ;; def=FStar.Math.Euclid.fsti(54,4-54,10); use=FStar.Math.Euclid.fsti(54,4-54,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Math.Euclid.is_gcd @x0 @x1 @x2)
     (Prims.l_and
      (Prims.l_and (FStar.Math.Euclid.divides @x2 @x0) (FStar.Math.Euclid.divides @x2 @x1))
      (Prims.l_Forall U_zero Prims.int (Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16 @x0 @x1 @x2))))
    :pattern ((FStar.Math.Euclid.is_gcd @x0 @x1 @x2))
    :qid defn_equation_FStar.Math.Euclid.is_gcd))
  :named defn_equation_FStar.Math.Euclid.is_gcd))
; Equation for FStar.Math.Euclid.is_gcd
;;; Fact-ids: Name FStar.Math.Euclid.is_gcd; Namespace FStar.Math.Euclid
(assert
 (! ;; def=FStar.Math.Euclid.fsti(54,4-54,10); use=FStar.Math.Euclid.fsti(54,4-54,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Math.Euclid.is_gcd @x0 @x1 @x2))
     ;; def=FStar.Math.Euclid.fsti(55,2-57,64); use=FStar.Math.Euclid.fsti(55,2-57,64)
     (and
      ;; def=FStar.Math.Euclid.fsti(55,2-55,15); use=FStar.Math.Euclid.fsti(55,2-55,15)
      (Valid
       ;; def=FStar.Math.Euclid.fsti(55,2-55,15); use=FStar.Math.Euclid.fsti(55,2-55,15)
       (FStar.Math.Euclid.divides @x2 @x0))
      ;; def=FStar.Math.Euclid.fsti(56,2-56,15); use=FStar.Math.Euclid.fsti(56,2-56,15)
      (Valid
       ;; def=FStar.Math.Euclid.fsti(56,2-56,15); use=FStar.Math.Euclid.fsti(56,2-56,15)
       (FStar.Math.Euclid.divides @x2 @x1))
      ;; def=FStar.Math.Euclid.fsti(57,2-57,64); use=FStar.Math.Euclid.fsti(57,2-57,64)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Prims.int)
          ;; def=FStar.Math.Euclid.fsti(57,14-57,27); use=FStar.Math.Euclid.fsti(57,14-57,27)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(57,14-57,27); use=FStar.Math.Euclid.fsti(57,14-57,27)
           (FStar.Math.Euclid.divides @x3 @x0))
          ;; def=FStar.Math.Euclid.fsti(57,31-57,44); use=FStar.Math.Euclid.fsti(57,31-57,44)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(57,31-57,44); use=FStar.Math.Euclid.fsti(57,31-57,44)
           (FStar.Math.Euclid.divides @x3 @x1)))
         ;; def=FStar.Math.Euclid.fsti(57,50-57,63); use=FStar.Math.Euclid.fsti(57,50-57,63)
         (Valid
          ;; def=FStar.Math.Euclid.fsti(57,50-57,63); use=FStar.Math.Euclid.fsti(57,50-57,63)
          (FStar.Math.Euclid.divides @x3 @x2)))
        :qid equation_FStar.Math.Euclid.is_gcd.1))))
    :pattern ((FStar.Math.Euclid.is_gcd @x0 @x1 @x2))
    :qid equation_FStar.Math.Euclid.is_gcd))
  :named equation_FStar.Math.Euclid.is_gcd))
; interpretation_Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16
;;; Fact-ids: Name FStar.Math.Euclid.is_gcd; Namespace FStar.Math.Euclid
(assert
 (! ;; def=FStar.Math.Euclid.fsti(57,2-57,64); use=FStar.Math.Euclid.fsti(57,2-57,64)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16 @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.l_and (FStar.Math.Euclid.divides @x0 @x1) (FStar.Math.Euclid.divides @x0 @x2))
      (FStar.Math.Euclid.divides @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16))
  :named interpretation_Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16))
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
;;; Fact-ids: Name FStar.Math.Euclid.is_gcd; Namespace FStar.Math.Euclid
(assert
 (! ;; def=FStar.Math.Euclid.fsti(57,2-57,64); use=FStar.Math.Euclid.fsti(57,2-57,64)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero Prims.int (Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16 @x0 @x1 @x2)))
     ;; def=FStar.Math.Euclid.fsti(57,2-57,64); use=FStar.Math.Euclid.fsti(57,2-57,64)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 Prims.int)
         ;; def=FStar.Math.Euclid.fsti(57,14-57,27); use=FStar.Math.Euclid.fsti(57,14-57,27)
         (Valid
          ;; def=FStar.Math.Euclid.fsti(57,14-57,27); use=FStar.Math.Euclid.fsti(57,14-57,27)
          (FStar.Math.Euclid.divides @x3 @x0))
         ;; def=FStar.Math.Euclid.fsti(57,31-57,44); use=FStar.Math.Euclid.fsti(57,31-57,44)
         (Valid
          ;; def=FStar.Math.Euclid.fsti(57,31-57,44); use=FStar.Math.Euclid.fsti(57,31-57,44)
          (FStar.Math.Euclid.divides @x3 @x1)))
        ;; def=FStar.Math.Euclid.fsti(57,50-57,63); use=FStar.Math.Euclid.fsti(57,50-57,63)
        (Valid
         ;; def=FStar.Math.Euclid.fsti(57,50-57,63); use=FStar.Math.Euclid.fsti(57,50-57,63)
         (FStar.Math.Euclid.divides @x3 @x2)))
       :qid l_quant_interp_360b3abe6acf5b69f6a2bdb94bdd8860.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero Prims.int (Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16 @x0 @x1 @x2))))
    :qid l_quant_interp_360b3abe6acf5b69f6a2bdb94bdd8860))
  :named l_quant_interp_360b3abe6acf5b69f6a2bdb94bdd8860))
; free var typing
;;; Fact-ids: Name FStar.Math.Euclid.is_gcd; Namespace FStar.Math.Euclid
(assert
 (! ;; def=FStar.Math.Euclid.fsti(54,4-54,10); use=FStar.Math.Euclid.fsti(54,4-54,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int) (HasType @x2 Prims.int))
     (HasType (FStar.Math.Euclid.is_gcd @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Math.Euclid.is_gcd @x0 @x1 @x2))
    :qid typing_FStar.Math.Euclid.is_gcd))
  :named typing_FStar.Math.Euclid.is_gcd))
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
; typing_Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16
;;; Fact-ids: Name FStar.Math.Euclid.is_gcd; Namespace FStar.Math.Euclid
(assert
 (! ;; def=FStar.Math.Euclid.fsti(57,2-57,64); use=FStar.Math.Euclid.fsti(57,2-57,64)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16 @x0 @x1 @x2)
     Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
    :pattern ((Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16 @x0 @x1 @x2))
    :qid typing_Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16))
  :named typing_Tm_abs_9e03c5eb0211fb354c3dcdde66ceff16))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (b: Prims.int) (c: Prims.int) (d: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.is_gcd a b c /\ FStar.Math.Euclid.is_gcd a b d /\
;     (forall (pure_result: Prims.unit). c = d \/ c = - d ==> p pure_result) ==>
;     FStar.Math.Euclid.divides c d /\ FStar.Math.Euclid.divides d c /\
;     (forall (pure_result: Prims.unit). c = d \/ c = - d ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_gcd_unique’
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
       (HasType @x0 Prims.int)
       (HasType @x1 Prims.int)
       (HasType @x2 Prims.int)
       (HasType @x3 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(64,12-64,24); use=FStar.Math.Euclid.fst(104,2-104,20)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(64,12-64,24); use=FStar.Math.Euclid.fst(104,2-104,20)
           (FStar.Math.Euclid.is_gcd @x0 @x1 @x2))
          ;; def=FStar.Math.Euclid.fsti(64,28-64,40); use=FStar.Math.Euclid.fst(104,2-104,20)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(64,28-64,40); use=FStar.Math.Euclid.fst(104,2-104,20)
           (FStar.Math.Euclid.is_gcd @x0 @x1 @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(104,2-104,20)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(65,12-65,27); use=FStar.Math.Euclid.fst(104,2-104,20)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(65,12-65,17); use=FStar.Math.Euclid.fst(104,2-104,20)
               (= @x2 @x3)
               ;; def=FStar.Math.Euclid.fsti(65,21-65,27); use=FStar.Math.Euclid.fst(104,2-104,20)
               (= @x2 (Prims.op_Minus @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(104,2-104,20)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(104,2-104,20)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(104,2-104,20)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(104,2-104,20)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(104,2-104,20)
         (and
          ;; def=FStar.Math.Euclid.fsti(20,12-20,25); use=FStar.Math.Euclid.fst(104,2-104,16)
          (or
           label_3
           ;; def=FStar.Math.Euclid.fsti(20,12-20,25); use=FStar.Math.Euclid.fst(104,2-104,16)
           (Valid
            ;; def=FStar.Math.Euclid.fsti(20,12-20,25); use=FStar.Math.Euclid.fst(104,2-104,16)
            (FStar.Math.Euclid.divides @x2 @x3)))
          ;; def=FStar.Math.Euclid.fsti(20,29-20,42); use=FStar.Math.Euclid.fst(104,2-104,16)
          (or
           label_4
           ;; def=FStar.Math.Euclid.fsti(20,29-20,42); use=FStar.Math.Euclid.fst(104,2-104,16)
           (Valid
            ;; def=FStar.Math.Euclid.fsti(20,29-20,42); use=FStar.Math.Euclid.fst(104,2-104,16)
            (FStar.Math.Euclid.divides @x3 @x2)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(104,2-104,20)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=FStar.Math.Euclid.fsti(21,12-21,27); use=FStar.Math.Euclid.fst(104,2-104,16)
              (or
               ;; def=FStar.Math.Euclid.fsti(21,12-21,17); use=FStar.Math.Euclid.fst(104,2-104,16)
               (= @x2 @x3)
               ;; def=FStar.Math.Euclid.fsti(21,21-21,27); use=FStar.Math.Euclid.fst(104,2-104,16)
               (= @x2 (Prims.op_Minus @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(104,2-104,20)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(104,2-104,20)
              (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.Math.Euclid.is_gcd_unique, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.is_gcd a a a ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_gcd_reflexive’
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
      (HasType @x0 Prims.int)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(106,25-106,27)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(67,37-67,51); use=FStar.Math.Euclid.fst(106,25-106,27)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(67,37-67,51); use=FStar.Math.Euclid.fst(106,25-106,27)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(67,37-67,51); use=FStar.Math.Euclid.fst(106,25-106,27)
                (FStar.Math.Euclid.is_gcd @x0 @x0 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(106,25-106,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(106,25-106,27)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(106,25-106,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(106,25-106,27)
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

; QUERY ID: (FStar.Math.Euclid.is_gcd_reflexive, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (b: Prims.int) (d: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.is_gcd a b d /\
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.is_gcd b a d ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_gcd_symmetric’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int) (HasType @x2 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(70,12-70,24); use=FStar.Math.Euclid.fst(108,29-108,31)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(70,12-70,24); use=FStar.Math.Euclid.fst(108,29-108,31)
           (FStar.Math.Euclid.is_gcd @x0 @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(108,29-108,31)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(71,12-71,24); use=FStar.Math.Euclid.fst(108,29-108,31)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(71,12-71,24); use=FStar.Math.Euclid.fst(108,29-108,31)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(71,12-71,24); use=FStar.Math.Euclid.fst(108,29-108,31)
                (FStar.Math.Euclid.is_gcd @x1 @x0 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(108,29-108,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(108,29-108,31)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(108,29-108,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(108,29-108,31)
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

; QUERY ID: (FStar.Math.Euclid.is_gcd_symmetric, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.is_gcd a 0 a ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_gcd_0’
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
      (HasType @x0 Prims.int)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(110,17-110,19)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(73,29-73,43); use=FStar.Math.Euclid.fst(110,17-110,19)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(73,29-73,43); use=FStar.Math.Euclid.fst(110,17-110,19)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(73,29-73,43); use=FStar.Math.Euclid.fst(110,17-110,19)
                (FStar.Math.Euclid.is_gcd @x0 (BoxInt 0) @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(110,17-110,19)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(110,17-110,19)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(110,17-110,19)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(110,17-110,19)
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

; QUERY ID: (FStar.Math.Euclid.is_gcd_0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.is_gcd a 1 1 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_gcd_1’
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
      (HasType @x0 Prims.int)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(112,17-112,19)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(75,29-75,43); use=FStar.Math.Euclid.fst(112,17-112,19)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(75,29-75,43); use=FStar.Math.Euclid.fst(112,17-112,19)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(75,29-75,43); use=FStar.Math.Euclid.fst(112,17-112,19)
                (FStar.Math.Euclid.is_gcd @x0 (BoxInt 1) (BoxInt 1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(112,17-112,19)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(112,17-112,19)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(112,17-112,19)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(112,17-112,19)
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

; QUERY ID: (FStar.Math.Euclid.is_gcd_1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (b: Prims.int) (d: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.is_gcd a (- b) d /\
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.is_gcd b a d ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: Prims.int) (y: Prims.int).
;             FStar.Math.Euclid.divides x y ==> FStar.Math.Euclid.divides x (- y)) ==>
;         (forall (pure_result: Prims.unit). - - b == b ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_gcd_minus’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int) (HasType @x2 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(78,12-78,27); use=FStar.Math.Euclid.fst(115,2-116,18)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(78,12-78,27); use=FStar.Math.Euclid.fst(115,2-116,18)
           (FStar.Math.Euclid.is_gcd @x0 (Prims.op_Minus @x1) @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(115,2-116,18)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(79,12-79,24); use=FStar.Math.Euclid.fst(115,2-116,18)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(79,12-79,24); use=FStar.Math.Euclid.fst(115,2-116,18)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(79,12-79,24); use=FStar.Math.Euclid.fst(115,2-116,18)
                (FStar.Math.Euclid.is_gcd @x1 @x0 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(115,2-116,18)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(115,2-116,18)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(115,2-116,18)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(115,2-116,18)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(115,12-115,26)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.Classical.fsti(233,12-233,43); use=FStar.Math.Euclid.fst(115,12-115,26)
             (forall ((@x5 Term) (@x6 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.int)
                 (HasType @x6 Prims.int)
                 ;; def=FStar.Classical.fsti(62,13-62,18); use=FStar.Math.Euclid.fst(115,12-115,26)
                 (Valid
                  ;; def=FStar.Classical.fsti(62,13-62,18); use=FStar.Math.Euclid.fst(115,12-115,26)
                  (FStar.Math.Euclid.divides @x5 @x6)))
                ;; def=FStar.Math.Euclid.fsti(29,12-29,28); use=FStar.Math.Euclid.fst(115,12-115,26)
                (Valid
                 ;; def=FStar.Math.Euclid.fsti(29,12-29,28); use=FStar.Math.Euclid.fst(115,12-115,26)
                 (FStar.Math.Euclid.divides @x5 (Prims.op_Minus @x6))))
               :qid @query.4)))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(116,2-116,16)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 Prims.unit)
                ;; def=FStar.Math.Euclid.fst(17,35-17,47); use=FStar.Math.Euclid.fst(116,2-116,16)
                (= (Prims.op_Minus (Prims.op_Minus @x1)) @x1))
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(116,2-116,16)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(116,2-116,16)
                (ApplyTT @x3 @x5)))
              :qid @query.5)))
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

; QUERY ID: (FStar.Math.Euclid.is_gcd_minus, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (b: Prims.int) (d: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.is_gcd a b d /\
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.is_gcd b a (- d) ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: Prims.int) (y: Prims.int).
;             FStar.Math.Euclid.divides x y ==> FStar.Math.Euclid.divides x (- y)) ==>
;         FStar.Math.Euclid.divides d a /\
;         (forall (pure_result: Prims.unit).
;             FStar.Math.Euclid.divides (- d) a ==>
;             FStar.Math.Euclid.divides d b /\
;             (forall (pure_result: Prims.unit). FStar.Math.Euclid.divides (- d) b ==> p pure_result))
;     )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_gcd_opp’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int) (HasType @x2 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(82,12-82,24); use=FStar.Math.Euclid.fst(119,2-121,17)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(82,12-82,24); use=FStar.Math.Euclid.fst(119,2-121,17)
           (FStar.Math.Euclid.is_gcd @x0 @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(119,2-121,17)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(83,12-83,27); use=FStar.Math.Euclid.fst(119,2-121,17)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(83,12-83,27); use=FStar.Math.Euclid.fst(119,2-121,17)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(83,12-83,27); use=FStar.Math.Euclid.fst(119,2-121,17)
                (FStar.Math.Euclid.is_gcd @x1 @x0 (Prims.op_Minus @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(119,2-121,17)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(119,2-121,17)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(119,2-121,17)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(119,2-121,17)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(119,12-119,26)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.Classical.fsti(233,12-233,43); use=FStar.Math.Euclid.fst(119,12-119,26)
             (forall ((@x5 Term) (@x6 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.int)
                 (HasType @x6 Prims.int)
                 ;; def=FStar.Classical.fsti(62,13-62,18); use=FStar.Math.Euclid.fst(119,12-119,26)
                 (Valid
                  ;; def=FStar.Classical.fsti(62,13-62,18); use=FStar.Math.Euclid.fst(119,12-119,26)
                  (FStar.Math.Euclid.divides @x5 @x6)))
                ;; def=FStar.Math.Euclid.fsti(29,12-29,28); use=FStar.Math.Euclid.fst(119,12-119,26)
                (Valid
                 ;; def=FStar.Math.Euclid.fsti(29,12-29,28); use=FStar.Math.Euclid.fst(119,12-119,26)
                 (FStar.Math.Euclid.divides @x5 (Prims.op_Minus @x6))))
               :qid @query.4)))
            ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(120,2-120,13)
            (and
             ;; def=FStar.Math.Euclid.fsti(32,12-32,25); use=FStar.Math.Euclid.fst(120,2-120,13)
             (or
              label_3
              ;; def=FStar.Math.Euclid.fsti(32,12-32,25); use=FStar.Math.Euclid.fst(120,2-120,13)
              (Valid
               ;; def=FStar.Math.Euclid.fsti(32,12-32,25); use=FStar.Math.Euclid.fst(120,2-120,13)
               (FStar.Math.Euclid.divides @x2 @x0)))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(120,2-120,13)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.unit)
                 ;; def=FStar.Math.Euclid.fsti(33,11-33,27); use=FStar.Math.Euclid.fst(120,2-120,13)
                 (Valid
                  ;; def=FStar.Math.Euclid.fsti(33,11-33,27); use=FStar.Math.Euclid.fst(120,2-120,13)
                  (FStar.Math.Euclid.divides (Prims.op_Minus @x2) @x0)))
                ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(121,2-121,13)
                (and
                 ;; def=FStar.Math.Euclid.fsti(32,12-32,25); use=FStar.Math.Euclid.fst(121,2-121,13)
                 (or
                  label_4
                  ;; def=FStar.Math.Euclid.fsti(32,12-32,25); use=FStar.Math.Euclid.fst(121,2-121,13)
                  (Valid
                   ;; def=FStar.Math.Euclid.fsti(32,12-32,25); use=FStar.Math.Euclid.fst(121,2-121,13)
                   (FStar.Math.Euclid.divides @x2 @x1)))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(121,2-121,13)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.unit)
                     ;; def=FStar.Math.Euclid.fsti(33,11-33,27); use=FStar.Math.Euclid.fst(121,2-121,13)
                     (Valid
                      ;; def=FStar.Math.Euclid.fsti(33,11-33,27); use=FStar.Math.Euclid.fst(121,2-121,13)
                      (FStar.Math.Euclid.divides (Prims.op_Minus @x2) @x1)))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(121,2-121,13)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(121,2-121,13)
                     (ApplyTT @x3 @x6)))
                   :qid @query.6))))
               :qid @query.5))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Math.Euclid.is_gcd_opp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (b: Prims.int) (q: Prims.int) (d: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.is_gcd a b d /\
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.is_gcd a (b + q * a) d ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         b + q * a - q * a = b ==>
;         (forall (pure_result: Prims.unit).
;             (forall (x: Prims.int) (y: Prims.int) (z: Prims.int).
;                 FStar.Math.Euclid.divides z x /\ FStar.Math.Euclid.divides z y ==>
;                 FStar.Math.Euclid.divides z (x + y)) ==>
;             (forall (pure_result: Prims.unit).
;                 (forall (x: Prims.int) (y: Prims.int) (z: Prims.int).
;                     FStar.Math.Euclid.divides z y ==> FStar.Math.Euclid.divides z (x * y)) ==>
;                 (forall (pure_result: Prims.unit).
;                     (forall (x: Prims.int) (y: Prims.int) (z: Prims.int).
;                         FStar.Math.Euclid.divides z x /\ FStar.Math.Euclid.divides z y ==>
;                         FStar.Math.Euclid.divides z (x - y)) ==>
;                     p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_gcd_plus’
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
       (HasType @x0 Prims.int)
       (HasType @x1 Prims.int)
       (HasType @x2 Prims.int)
       (HasType @x3 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fsti(86,12-86,24); use=FStar.Math.Euclid.fst(124,2-127,66)
          (Valid
           ;; def=FStar.Math.Euclid.fsti(86,12-86,24); use=FStar.Math.Euclid.fst(124,2-127,66)
           (FStar.Math.Euclid.is_gcd @x0 @x1 @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(124,2-127,66)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Math.Euclid.fsti(87,12-87,34); use=FStar.Math.Euclid.fst(124,2-127,66)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fsti(87,12-87,34); use=FStar.Math.Euclid.fst(124,2-127,66)
               (Valid
                ;; def=FStar.Math.Euclid.fsti(87,12-87,34); use=FStar.Math.Euclid.fst(124,2-127,66)
                (FStar.Math.Euclid.is_gcd @x0 (Prims.op_Addition @x1 (Prims.op_Star @x2 @x0)) @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(124,2-127,66)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(124,2-127,66)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(124,2-127,66)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(124,2-127,66)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(124,2-124,11)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=FStar.Math.Euclid.fst(23,32-23,47); use=FStar.Math.Euclid.fst(124,2-124,11)
             (=
              (Prims.op_Subtraction
               (Prims.op_Addition @x1 (Prims.op_Star @x2 @x0))
               (Prims.op_Star @x2 @x0))
              @x1))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(125,12-125,26)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 Prims.unit)
                ;; def=FStar.Classical.fsti(252,12-252,56); use=FStar.Math.Euclid.fst(125,12-125,26)
                (forall ((@x7 Term) (@x8 Term) (@x9 Term))
                 (! (implies
                   (and
                    (HasType @x7 Prims.int)
                    (HasType @x8 Prims.int)
                    (HasType @x9 Prims.int)
                    ;; def=FStar.Math.Euclid.fsti(36,12-36,25); use=FStar.Math.Euclid.fst(125,12-125,26)
                    (Valid
                     ;; def=FStar.Math.Euclid.fsti(36,12-36,25); use=FStar.Math.Euclid.fst(125,12-125,26)
                     (FStar.Math.Euclid.divides @x9 @x7))
                    ;; def=FStar.Math.Euclid.fsti(36,29-36,42); use=FStar.Math.Euclid.fst(125,12-125,26)
                    (Valid
                     ;; def=FStar.Math.Euclid.fsti(36,29-36,42); use=FStar.Math.Euclid.fst(125,12-125,26)
                     (FStar.Math.Euclid.divides @x9 @x8)))
                   ;; def=FStar.Math.Euclid.fsti(37,12-37,31); use=FStar.Math.Euclid.fst(125,12-125,26)
                   (Valid
                    ;; def=FStar.Math.Euclid.fsti(37,12-37,31); use=FStar.Math.Euclid.fst(125,12-125,26)
                    (FStar.Math.Euclid.divides @x9 (Prims.op_Addition @x7 @x8))))
                  :qid @query.5)))
               ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(126,12-126,26)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 Prims.unit)
                   ;; def=FStar.Classical.fsti(252,12-252,56); use=FStar.Math.Euclid.fst(126,12-126,26)
                   (forall ((@x8 Term) (@x9 Term) (@x10 Term))
                    (! (implies
                      (and
                       (HasType @x8 Prims.int)
                       (HasType @x9 Prims.int)
                       (HasType @x10 Prims.int)
                       ;; def=FStar.Math.Euclid.fsti(44,12-44,25); use=FStar.Math.Euclid.fst(126,12-126,26)
                       (Valid
                        ;; def=FStar.Math.Euclid.fsti(44,12-44,25); use=FStar.Math.Euclid.fst(126,12-126,26)
                        (FStar.Math.Euclid.divides @x10 @x9)))
                      ;; def=FStar.Math.Euclid.fsti(45,12-45,31); use=FStar.Math.Euclid.fst(126,12-126,26)
                      (Valid
                       ;; def=FStar.Math.Euclid.fsti(45,12-45,31); use=FStar.Math.Euclid.fst(126,12-126,26)
                       (FStar.Math.Euclid.divides @x10 (Prims.op_Star @x8 @x9))))
                     :qid @query.7)))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(127,12-127,26)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 Prims.unit)
                      ;; def=FStar.Classical.fsti(252,12-252,56); use=FStar.Math.Euclid.fst(127,12-127,26)
                      (forall ((@x9 Term) (@x10 Term) (@x11 Term))
                       (! (implies
                         (and
                          (HasType @x9 Prims.int)
                          (HasType @x10 Prims.int)
                          (HasType @x11 Prims.int)
                          ;; def=FStar.Math.Euclid.fsti(40,12-40,25); use=FStar.Math.Euclid.fst(127,12-127,26)
                          (Valid
                           ;; def=FStar.Math.Euclid.fsti(40,12-40,25); use=FStar.Math.Euclid.fst(127,12-127,26)
                           (FStar.Math.Euclid.divides @x11 @x9))
                          ;; def=FStar.Math.Euclid.fsti(40,29-40,42); use=FStar.Math.Euclid.fst(127,12-127,26)
                          (Valid
                           ;; def=FStar.Math.Euclid.fsti(40,29-40,42); use=FStar.Math.Euclid.fst(127,12-127,26)
                           (FStar.Math.Euclid.divides @x11 @x10)))
                         ;; def=FStar.Math.Euclid.fsti(41,12-41,31); use=FStar.Math.Euclid.fst(127,12-127,26)
                         (Valid
                          ;; def=FStar.Math.Euclid.fsti(41,12-41,31); use=FStar.Math.Euclid.fst(127,12-127,26)
                          (FStar.Math.Euclid.divides @x11 (Prims.op_Subtraction @x9 @x10))))
                        :qid @query.9)))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(127,12-127,26)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(127,12-127,26)
                      (ApplyTT @x4 @x8)))
                    :qid @query.8)))
                 :qid @query.6)))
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

; QUERY ID: (FStar.Math.Euclid.is_gcd_plus, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (b: Prims.int) (q: Prims.int) (d: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Math.Euclid.is_gcd b (a - q * b) d /\
;     (forall (pure_result: Prims.unit). FStar.Math.Euclid.is_gcd a b d ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         a - q * b + q * b = a ==>
;         FStar.Math.Euclid.is_gcd b (a - q * b) d /\
;         (forall (pure_result: Prims.unit).
;             FStar.Math.Euclid.is_gcd b (a - q * b + q * b) d ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_gcd_for_euclid’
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
       (HasType @x0 Prims.int)
       (HasType @x1 Prims.int)
       (HasType @x2 Prims.int)
       (HasType @x3 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Euclid.fst(134,12-134,34); use=FStar.Math.Euclid.fst(137,2-138,31)
          (Valid
           ;; def=FStar.Math.Euclid.fst(134,12-134,34); use=FStar.Math.Euclid.fst(137,2-138,31)
           (FStar.Math.Euclid.is_gcd @x1 (Prims.op_Subtraction @x0 (Prims.op_Star @x2 @x1)) @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(137,2-138,31)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Math.Euclid.fst(135,12-135,24); use=FStar.Math.Euclid.fst(137,2-138,31)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fst(135,12-135,24); use=FStar.Math.Euclid.fst(137,2-138,31)
               (Valid
                ;; def=FStar.Math.Euclid.fst(135,12-135,24); use=FStar.Math.Euclid.fst(137,2-138,31)
                (FStar.Math.Euclid.is_gcd @x0 @x1 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(137,2-138,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(137,2-138,31)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(137,2-138,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(137,2-138,31)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(137,2-137,11)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=FStar.Math.Euclid.fst(20,32-20,47); use=FStar.Math.Euclid.fst(137,2-137,11)
             (=
              (Prims.op_Addition
               (Prims.op_Subtraction @x0 (Prims.op_Star @x2 @x1))
               (Prims.op_Star @x2 @x1))
              @x0))
            ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Euclid.fst(138,2-138,13)
            (and
             ;; def=FStar.Math.Euclid.fsti(86,12-86,24); use=FStar.Math.Euclid.fst(138,2-138,13)
             (or
              label_3
              ;; def=FStar.Math.Euclid.fsti(86,12-86,24); use=FStar.Math.Euclid.fst(138,2-138,13)
              (Valid
               ;; def=FStar.Math.Euclid.fsti(86,12-86,24); use=FStar.Math.Euclid.fst(138,2-138,13)
               (FStar.Math.Euclid.is_gcd @x1 (Prims.op_Subtraction @x0 (Prims.op_Star @x2 @x1)) @x3)))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(138,2-138,13)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 Prims.unit)
                 ;; def=FStar.Math.Euclid.fsti(87,12-87,34); use=FStar.Math.Euclid.fst(138,2-138,13)
                 (Valid
                  ;; def=FStar.Math.Euclid.fsti(87,12-87,34); use=FStar.Math.Euclid.fst(138,2-138,13)
                  (FStar.Math.Euclid.is_gcd
                   @x1
                   (Prims.op_Addition
                    (Prims.op_Subtraction @x0 (Prims.op_Star @x2 @x1))
                    (Prims.op_Star @x2 @x1))
                   @x3)))
                ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(138,2-138,13)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(138,2-138,13)
                 (ApplyTT @x4 @x6)))
               :qid @query.4))))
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

; QUERY ID: (FStar.Math.Euclid.is_gcd_for_euclid, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (u153: Prims.int) (v: Prims.nonzero).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     u153 = v * (u153 / v) + u153 % v ==> u153 - u153 / v * v = u153 % v
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_div_mod'’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
      ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(142,4-142,17)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.unit)
          ;; def=FStar.Math.Lemmas.fsti(169,47-169,72); use=FStar.Math.Euclid.fst(142,4-142,17)
          (=
           @x0
           (Prims.op_Addition
            (Prims.op_Star @x1 (Prims.op_Division @x0 @x1))
            (Prims.op_Modulus @x0 @x1))))
         ;; def=FStar.Math.Euclid.fst(141,11-141,36); use=FStar.Math.Euclid.fst(142,4-142,21)
         (or
          label_1
          ;; def=FStar.Math.Euclid.fst(141,11-141,36); use=FStar.Math.Euclid.fst(142,4-142,21)
          (=
           (Prims.op_Subtraction @x0 (Prims.op_Star (Prims.op_Division @x0 @x1) @x1))
           (Prims.op_Modulus @x0 @x1))))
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

; QUERY ID: (FStar.Math.Euclid.lemma_div_mod', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (p: Prims.nonzero).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). a - a / p * p == a % p ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit). a = p * (a / p) + a % p ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_div_mod_alt’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(154,2-154,19)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Math.Euclid.fst(153,8-153,34); use=FStar.Math.Euclid.fst(154,2-154,19)
              (or
               label_2
               ;; def=FStar.Math.Euclid.fst(153,8-153,34); use=FStar.Math.Euclid.fst(154,2-154,19)
               (=
                (Prims.op_Subtraction @x0 (Prims.op_Star (Prims.op_Division @x0 @x1) @x1))
                (Prims.op_Modulus @x0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(154,2-154,19)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(154,2-154,19)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(154,2-154,19)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(154,2-154,19)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Euclid.fst(154,2-154,19)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Math.Lemmas.fsti(169,47-169,72); use=FStar.Math.Euclid.fst(154,2-154,15)
             (=
              @x0
              (Prims.op_Addition
               (Prims.op_Star @x1 (Prims.op_Division @x0 @x1))
               (Prims.op_Modulus @x0 @x1))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(154,2-154,19)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Euclid.fst(154,2-154,19)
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

; QUERY ID: (FStar.Math.Euclid.lemma_div_mod_alt, 1)
; STATUS: unsat
