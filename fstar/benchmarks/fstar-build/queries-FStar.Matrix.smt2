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

(declare-fun FStar.IntegerIntervals.interval (Term Term) Term)
(declare-fun FStar.IntegerIntervals.interval_condition (Term Term Term) Term)
(declare-fun FStar.IntegerIntervals.interval_type (Term Term) Term)
(declare-fun FStar.IntegerIntervals.under (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.prop () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_97ae7a69cd5f02d44d6644f169486ebb (Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 (Term Term) Term)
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
; Equation for FStar.IntegerIntervals.interval
;;; Fact-ids: Name FStar.IntegerIntervals.interval; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(38,5-38,13); use=FStar.IntegerIntervals.fst(38,5-38,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.IntegerIntervals.interval @x0 @x1)
     (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1))
    :pattern ((FStar.IntegerIntervals.interval @x0 @x1))
    :qid equation_FStar.IntegerIntervals.interval))
  :named equation_FStar.IntegerIntervals.interval))
; Equation for FStar.IntegerIntervals.interval_condition
;;; Fact-ids: Name FStar.IntegerIntervals.interval_condition; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(33,4-33,22); use=FStar.IntegerIntervals.fst(33,4-33,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.IntegerIntervals.interval_condition @x0 @x1 @x2)
     (Prims.op_AmpAmp (Prims.op_LessThanOrEqual @x0 @x2) (Prims.op_LessThan @x2 @x1)))
    :pattern ((FStar.IntegerIntervals.interval_condition @x0 @x1 @x2))
    :qid equation_FStar.IntegerIntervals.interval_condition))
  :named equation_FStar.IntegerIntervals.interval_condition))
; Equation for FStar.IntegerIntervals.interval_type
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,5-35,18); use=FStar.IntegerIntervals.fst(35,5-35,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.IntegerIntervals.interval_type @x0 @x1)
     (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1))
    :pattern ((FStar.IntegerIntervals.interval_type @x0 @x1))
    :qid equation_FStar.IntegerIntervals.interval_type))
  :named equation_FStar.IntegerIntervals.interval_type))
; Equation for FStar.IntegerIntervals.under
;;; Fact-ids: Name FStar.IntegerIntervals.under; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(47,5-47,10); use=FStar.IntegerIntervals.fst(47,5-47,10)
  (forall ((@x0 Term))
   (! (= (FStar.IntegerIntervals.under @x0) (FStar.IntegerIntervals.interval (BoxInt 0) @x0))
    :pattern ((FStar.IntegerIntervals.under @x0))
    :qid equation_FStar.IntegerIntervals.under))
  :named equation_FStar.IntegerIntervals.under))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_97ae7a69cd5f02d44d6644f169486ebb
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,31-35,80); use=FStar.IntegerIntervals.fst(35,31-35,80)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1)))
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
    :pattern
     ((Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1))))
    :qid haseqTm_refine_97ae7a69cd5f02d44d6644f169486ebb))
  :named haseqTm_refine_97ae7a69cd5f02d44d6644f169486ebb))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_fcf1a3596fffd49dd2e91f2678358f19
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(35,47-35,78)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1))))
    :qid haseqTm_refine_fcf1a3596fffd49dd2e91f2678358f19))
  :named haseqTm_refine_fcf1a3596fffd49dd2e91f2678358f19))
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
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! ;; def=Prims.fst(645,11-645,24); use=Prims.fst(645,11-645,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
    :qid refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
  :named refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement_interpretation
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,31-35,80); use=FStar.IntegerIntervals.fst(35,31-35,80)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.IntegerIntervals.fst(35,42-35,78)
      (= @x1 (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x2 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_97ae7a69cd5f02d44d6644f169486ebb))
  :named refinement_interpretation_Tm_refine_97ae7a69cd5f02d44d6644f169486ebb))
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
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(35,47-35,78)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.IntegerIntervals.fst(35,53-35,77); use=FStar.IntegerIntervals.fst(35,53-35,77)
      (BoxBool_proj_0 (FStar.IntegerIntervals.interval_condition @x2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
  :named refinement_interpretation_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,31-35,80); use=FStar.IntegerIntervals.fst(35,31-35,80)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1) (Tm_type (U_succ U_zero)))
    :pattern
     ((HasType (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_97ae7a69cd5f02d44d6644f169486ebb))
  :named refinement_kinding_Tm_refine_97ae7a69cd5f02d44d6644f169486ebb))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(35,47-35,78)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
  :named refinement_kinding_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.interval; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(38,5-38,13); use=FStar.IntegerIntervals.fst(38,5-38,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType
      (FStar.IntegerIntervals.interval @x0 @x1)
      (FStar.IntegerIntervals.interval_type @x0 @x1)))
    :pattern ((FStar.IntegerIntervals.interval @x0 @x1))
    :qid typing_FStar.IntegerIntervals.interval))
  :named typing_FStar.IntegerIntervals.interval))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.interval_condition; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(33,4-33,22); use=FStar.IntegerIntervals.fst(33,4-33,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int) (HasType @x2 Prims.int))
     (HasType (FStar.IntegerIntervals.interval_condition @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.IntegerIntervals.interval_condition @x0 @x1 @x2))
    :qid typing_FStar.IntegerIntervals.interval_condition))
  :named typing_FStar.IntegerIntervals.interval_condition))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,5-35,18); use=FStar.IntegerIntervals.fst(35,5-35,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (FStar.IntegerIntervals.interval_type @x0 @x1) (Tm_type (U_succ U_zero))))
    :pattern ((FStar.IntegerIntervals.interval_type @x0 @x1))
    :qid typing_FStar.IntegerIntervals.interval_type))
  :named typing_FStar.IntegerIntervals.interval_type))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.under; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(47,5-47,10); use=FStar.IntegerIntervals.fst(47,5-47,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType
      (FStar.IntegerIntervals.under @x0)
      (FStar.IntegerIntervals.interval_type (BoxInt 0) @x0)))
    :pattern ((FStar.IntegerIntervals.under @x0))
    :qid typing_FStar.IntegerIntervals.under))
  :named typing_FStar.IntegerIntervals.under))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
; free var typing
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid typing_Prims.op_LessThan))
  :named typing_Prims.op_LessThan))
; free var typing
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid typing_Prims.op_LessThanOrEqual))
  :named typing_Prims.op_LessThanOrEqual))
; free var typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
(push) ;; push{1
; universe local constant
(declare-fun uu___24 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (c: Type) (m: Prims.pos) (n: Prims.pos).
;   (m > 0 ==> m >= 0) /\
;   (forall (_: FStar.IntegerIntervals.under m).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let matrix_generator’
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
      (and (HasType @x0 (Tm_type uu___24)) (HasType @x1 Prims.pos) (HasType @x2 Prims.pos))
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(37,43-37,44)
        (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(37,43-37,44)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(37,43-37,44)
         (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (FStar.IntegerIntervals.under @x1))
           ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(37,54-37,55)
           (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(37,54-37,55)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(37,54-37,55)
           (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.matrix_generator, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_True () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Addition@tok () Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Star@tok () Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; _: int -> _: int -> int
(declare-fun Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.int_multiply_cm; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Star@tok))
  :named @kick_partial_app_1dfe2940aab437e3a51b0ac4a69b8081))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.int_plus_cm; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Addition@tok))
  :named @kick_partial_app_e6040789326ec4b020bc6baa631c67f4))
; interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623)
     (and
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
    :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
  :named Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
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
; function token typing
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Prims.op_Addition@tok Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
     ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x1) @x2) (Prims.op_Addition @x1 @x2))
       :pattern ((Prims.op_Addition @x1 @x2))
       :qid function_token_typing_Prims.op_Addition.1)))
    :pattern ((ApplyTT @x0 Prims.op_Addition@tok))
    :qid function_token_typing_Prims.op_Addition))
  :named function_token_typing_Prims.op_Addition))
; function token typing
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Prims.op_Star@tok Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
     ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT Prims.op_Star@tok @x1) @x2) (Prims.op_Star @x1 @x2))
       :pattern ((Prims.op_Star @x1 @x2))
       :qid function_token_typing_Prims.op_Star.1)))
    :pattern ((ApplyTT @x0 Prims.op_Star@tok))
    :qid function_token_typing_Prims.op_Star))
  :named function_token_typing_Prims.op_Star))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
; kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (HasType Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 (Tm_type U_zero))
  :named kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Star @x0 @x1) (BoxInt (* (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid primitive_Prims.op_Star))
  :named primitive_Prims.op_Star))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! (IsTotFun Prims.op_Addition@tok) :named primitive_tot_fun_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term))
   (! (IsTotFun (ApplyTT Prims.op_Addition@tok @x0))
    :pattern ((ApplyTT Prims.op_Addition@tok @x0))
    :qid primitive_tot_fun_Prims.op_Addition.1))
  :named primitive_tot_fun_Prims.op_Addition.1))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (IsTotFun Prims.op_Star@tok) :named primitive_tot_fun_Prims.op_Star))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term))
   (! (IsTotFun (ApplyTT Prims.op_Star@tok @x0))
    :pattern ((ApplyTT Prims.op_Star@tok @x0))
    :qid primitive_tot_fun_Prims.op_Star.1))
  :named primitive_tot_fun_Prims.op_Star.1))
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
; Name-token correspondence
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1) (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1))
    :qid token_correspondence_Prims.op_Addition))
  :named token_correspondence_Prims.op_Addition))
; Name-token correspondence
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.op_Star@tok @x0) @x1) (Prims.op_Star @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.op_Star@tok @x0) @x1))
    :qid token_correspondence_Prims.op_Star))
  :named token_correspondence_Prims.op_Star))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos)
;   (n: Prims.pos)
;   (i: FStar.IntegerIntervals.under m)
;   (j: FStar.IntegerIntervals.under n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). i * n + j < m * n ==> p pure_result) ==>
;     i * n <= (m - 1) * n /\
;     (forall (pure_result: Prims.unit). i * n <= (m - 1) * n ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let flattened_index_is_under_flattened_size’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.IntegerIntervals.under @x0))
       (HasType @x3 (FStar.IntegerIntervals.under @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(45,32-45,55)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Matrix.fsti(45,10-45,29); use=FStar.Matrix.fsti(45,32-45,55)
              (or
               label_2
               ;; def=FStar.Matrix.fsti(45,10-45,29); use=FStar.Matrix.fsti(45,32-45,55)
               (<
                (BoxInt_proj_0 (Prims.op_Addition (Prims.op_Star @x2 @x1) @x3))
                (BoxInt_proj_0 (Prims.op_Star @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(45,32-45,55)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(45,32-45,55)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(45,32-45,55)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(45,32-45,55)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.Matrix.fsti(45,32-45,55)
         (and
          ;; def=FStar.Matrix.fsti(45,39-45,55); use=FStar.Matrix.fsti(45,39-45,55)
          (or
           label_3
           ;; def=FStar.Matrix.fsti(45,39-45,55); use=FStar.Matrix.fsti(45,39-45,55)
           (<=
            (BoxInt_proj_0 (Prims.op_Star @x2 @x1))
            (BoxInt_proj_0 (Prims.op_Star (Prims.op_Subtraction @x0 (BoxInt 1)) @x1))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(45,32-45,55)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=FStar.Matrix.fsti(45,39-45,55); use=FStar.Matrix.fsti(45,32-45,38)
              (<=
               (BoxInt_proj_0 (Prims.op_Star @x2 @x1))
               (BoxInt_proj_0 (Prims.op_Star (Prims.op_Subtraction @x0 (BoxInt 1)) @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(45,32-45,55)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(45,32-45,55)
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Matrix.flattened_index_is_under_flattened_size, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos).
;   (m > 0 ==> m >= 0) /\
;   (forall (i: FStar.IntegerIntervals.under m).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let flattened_index_is_under_flattened_size’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(45,32-45,55)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(44,65-44,66)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(45,32-45,55)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (FStar.IntegerIntervals.under @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(45,32-45,55)
           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(44,78-44,79)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(45,32-45,55)
           (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.flattened_index_is_under_flattened_size, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos)
;   (n: Prims.pos)
;   (i: FStar.IntegerIntervals.under m)
;   (j: FStar.IntegerIntervals.under n).
;   m * n >= 0 /\
;   (forall (pure_result: Prims.unit).
;       i * n + j < m * n ==> FStar.IntegerIntervals.interval_condition 0 (m * n) (i * n + j))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let get_ij’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.IntegerIntervals.under @x0))
       (HasType @x3 (FStar.IntegerIntervals.under @x1)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(49,55-50,43)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(49,55-49,60)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(50,4-50,60)
        (>= (BoxInt_proj_0 (Prims.op_Star @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(50,4-50,43)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Matrix.fsti(45,10-45,29); use=FStar.Matrix.fsti(50,4-50,43)
           (<
            (BoxInt_proj_0 (Prims.op_Addition (Prims.op_Star @x2 @x1) @x3))
            (BoxInt_proj_0 (Prims.op_Star @x0 @x1))))
          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(50,53-50,60)
          (or
           label_2
           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(50,53-50,60)
           (BoxBool_proj_0
            (FStar.IntegerIntervals.interval_condition
             (BoxInt 0)
             (Prims.op_Star @x0 @x1)
             (Prims.op_Addition (Prims.op_Star @x2 @x1) @x3)))))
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

; QUERY ID: (FStar.Matrix.get_ij, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos).
;   (m > 0 ==> m >= 0) /\
;   (forall (i: FStar.IntegerIntervals.under m).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let get_ij’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(50,4-50,60)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(49,31-49,32)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(50,4-50,60)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (FStar.IntegerIntervals.under @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(50,4-50,60)
           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(49,44-49,45)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(50,4-50,60)
           (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.get_ij, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Division (Term Term) Term)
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
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos) (ij: FStar.IntegerIntervals.under (m * n)).
;   (m > 0 ==> m >= 0) /\
;   (n > 0 ==> n <> 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: Prims.int).
;           ij / n == any_result ==> FStar.IntegerIntervals.interval_condition 0 m (ij / n)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let get_i’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(54,47-54,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(54,51-54,57)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(54,47-54,48)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(54,51-54,57)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(54,56-54,57)
        (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Matrix.fsti(54,56-54,57)
        (or
         label_2
         ;; def=Prims.fst(648,22-648,28); use=FStar.Matrix.fsti(54,56-54,57)
         (not (= @x1 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(54,51-54,57)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=FStar.Matrix.fsti(54,51-54,57); use=FStar.Matrix.fsti(54,51-54,57)
           (= @x1 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(54,51-54,57)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.Matrix.fsti(54,41-54,57); use=FStar.Matrix.fsti(54,51-54,57)
              (= (Prims.op_Division @x2 @x1) @x4))
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(54,51-54,57)
             (or
              label_3
              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(54,51-54,57)
              (BoxBool_proj_0
               (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x0 (Prims.op_Division @x2 @x1)))))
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

; QUERY ID: (FStar.Matrix.get_i, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.int *) m * n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let get_i’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(54,32-54,37)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(54,51-54,57)
       (>= (BoxInt_proj_0 (Prims.op_Star @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.get_i, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Modulus (Term Term) Term)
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
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos) (ij: FStar.IntegerIntervals.under (m * n)).
;   (n > 0 ==> n >= 0) /\
;   (n > 0 ==> n <> 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: Prims.int).
;           ij % n == any_result ==> FStar.IntegerIntervals.interval_condition 0 n (ij % n)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let get_j’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(55,47-55,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(55,51-55,57)
        (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(55,47-55,48)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(55,51-55,57)
         (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(55,56-55,57)
        (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Matrix.fsti(55,56-55,57)
        (or
         label_2
         ;; def=Prims.fst(648,22-648,28); use=FStar.Matrix.fsti(55,56-55,57)
         (not (= @x1 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(55,51-55,57)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=FStar.Matrix.fsti(55,51-55,57); use=FStar.Matrix.fsti(55,51-55,57)
           (= @x1 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(55,51-55,57)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.Matrix.fsti(55,41-55,57); use=FStar.Matrix.fsti(55,51-55,57)
              (= (Prims.op_Modulus @x2 @x1) @x4))
             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(55,51-55,57)
             (or
              label_3
              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(55,51-55,57)
              (BoxBool_proj_0
               (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x1 (Prims.op_Modulus @x2 @x1)))))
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

; QUERY ID: (FStar.Matrix.get_j, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.int *) m * n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let get_j’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(55,32-55,37)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(55,51-55,57)
       (>= (BoxInt_proj_0 (Prims.op_Star @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.get_j, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Matrix.get_i (Term Term Term) Term)
(declare-fun FStar.Matrix.get_ij (Term Term Term Term) Term)
(declare-fun FStar.Matrix.get_j (Term Term Term) Term)
; Equation for FStar.Matrix.get_i
;;; Fact-ids: Name FStar.Matrix.get_i; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(54,4-54,9); use=FStar.Matrix.fsti(54,4-54,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Matrix.get_i @x0 @x1 @x2) (Prims.op_Division @x2 @x1))
    :pattern ((FStar.Matrix.get_i @x0 @x1 @x2))
    :qid equation_FStar.Matrix.get_i))
  :named equation_FStar.Matrix.get_i))
; Equation for FStar.Matrix.get_ij
;;; Fact-ids: Name FStar.Matrix.get_ij; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(49,4-49,10); use=FStar.Matrix.fsti(49,4-49,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Matrix.get_ij @x0 @x1 @x2 @x3) (Prims.op_Addition (Prims.op_Star @x2 @x1) @x3))
    :pattern ((FStar.Matrix.get_ij @x0 @x1 @x2 @x3))
    :qid equation_FStar.Matrix.get_ij))
  :named equation_FStar.Matrix.get_ij))
; Equation for FStar.Matrix.get_j
;;; Fact-ids: Name FStar.Matrix.get_j; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(55,4-55,9); use=FStar.Matrix.fsti(55,4-55,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Matrix.get_j @x0 @x1 @x2) (Prims.op_Modulus @x2 @x1))
    :pattern ((FStar.Matrix.get_j @x0 @x1 @x2))
    :qid equation_FStar.Matrix.get_j))
  :named equation_FStar.Matrix.get_j))
; free var typing
;;; Fact-ids: Name FStar.Matrix.get_i; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(54,4-54,9); use=FStar.Matrix.fsti(54,4-54,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))
     (HasType (FStar.Matrix.get_i @x0 @x1 @x2) (FStar.IntegerIntervals.under @x0)))
    :pattern ((FStar.Matrix.get_i @x0 @x1 @x2))
    :qid typing_FStar.Matrix.get_i))
  :named typing_FStar.Matrix.get_i))
; free var typing
;;; Fact-ids: Name FStar.Matrix.get_ij; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(49,4-49,10); use=FStar.Matrix.fsti(49,4-49,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.IntegerIntervals.under @x0))
      (HasType @x3 (FStar.IntegerIntervals.under @x1)))
     (HasType
      (FStar.Matrix.get_ij @x0 @x1 @x2 @x3)
      (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))
    :pattern ((FStar.Matrix.get_ij @x0 @x1 @x2 @x3))
    :qid typing_FStar.Matrix.get_ij))
  :named typing_FStar.Matrix.get_ij))
; free var typing
;;; Fact-ids: Name FStar.Matrix.get_j; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(55,4-55,9); use=FStar.Matrix.fsti(55,4-55,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))
     (HasType (FStar.Matrix.get_j @x0 @x1 @x2) (FStar.IntegerIntervals.under @x1)))
    :pattern ((FStar.Matrix.get_j @x0 @x1 @x2))
    :qid typing_FStar.Matrix.get_j))
  :named typing_FStar.Matrix.get_j))
(push) ;; push{1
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
 (! ;; def=FStar.Matrix.fsti(60,4-60,76); use=FStar.Matrix.fsti(61,2-63,25)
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
(declare-fun Tm_refine_6959ac18c29651968b9d17a7c939bd69 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Matrix.fsti(61,2-63,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6959ac18c29651968b9d17a7c939bd69))
  :named refinement_kinding_Tm_refine_6959ac18c29651968b9d17a7c939bd69))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Matrix.fsti(61,2-63,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.IntegerIntervals.fst(35,53-35,77); use=FStar.Matrix.fsti(61,2-63,25)
      (BoxBool_proj_0 (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x2)))
    :qid refinement_interpretation_Tm_refine_6959ac18c29651968b9d17a7c939bd69))
  :named refinement_interpretation_Tm_refine_6959ac18c29651968b9d17a7c939bd69))
; haseq for Tm_refine_6959ac18c29651968b9d17a7c939bd69
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Matrix.fsti(61,2-63,25)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0))))
    :qid haseqTm_refine_6959ac18c29651968b9d17a7c939bd69))
  :named haseqTm_refine_6959ac18c29651968b9d17a7c939bd69))

; Encoding query formula : forall (m: Prims.pos)
;   (n: Prims.pos)
;   (i: FStar.IntegerIntervals.under m)
;   (j: FStar.IntegerIntervals.under n).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (m > 0 ==> m >= 0) /\
;       (forall (any_result: Prims.pos).
;           m == any_result ==>
;           (forall (any_result: FStar.IntegerIntervals.interval_type 0 m).
;               FStar.IntegerIntervals.under m == any_result ==>
;               FStar.IntegerIntervals.under m ==
;               t:
;               Prims.int{FStar.IntegerIntervals.interval_condition 0 m t} ==>
;               Prims.hasEq (FStar.IntegerIntervals.under m))) /\
;       (FStar.Matrix.get_i m n (FStar.Matrix.get_ij m n i j) = i ==>
;         (n > 0 ==> n >= 0) /\
;         (forall (any_result: Prims.pos).
;             n == any_result ==>
;             (forall (any_result: FStar.IntegerIntervals.interval_type 0 n).
;                 FStar.IntegerIntervals.under n == any_result ==>
;                 FStar.IntegerIntervals.under n ==
;                 t:
;                 Prims.int{FStar.IntegerIntervals.interval_condition 0 n t} ==>
;                 Prims.hasEq (FStar.IntegerIntervals.under n))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Matrix.get_i m n (FStar.Matrix.get_ij m n i j) = i /\
;           FStar.Matrix.get_j m n (FStar.Matrix.get_ij m n i j) = j ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           i * n + j < m * n ==>
;           (forall (pure_result: Prims.unit).
;               (j + i * n) % n = j % n ==>
;               (forall (pure_result: Prims.unit). (j + i * n) / n = j / n + i ==> p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let consistency_of_i_j’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.IntegerIntervals.under @x0))
       (HasType @x3 (FStar.IntegerIntervals.under @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Matrix.fsti(61,2-63,25); use=FStar.Matrix.fsti(61,2-63,25)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(61,2-63,25)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(61,2-63,25)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(60,17-60,18)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(61,2-63,25)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(61,2-63,25)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 Prims.pos)
               ;; def=FStar.IntegerIntervals.fst(47,12-47,13); use=FStar.Matrix.fsti(61,2-63,25)
               (= @x0 @x5))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(61,2-63,25)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (FStar.IntegerIntervals.interval_type (BoxInt 0) @x0))
                  ;; def=Prims.fst(556,34-556,40); use=FStar.Matrix.fsti(61,2-63,25)
                  (= (FStar.IntegerIntervals.under @x0) @x6)
                  ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Matrix.fsti(61,2-63,25)
                  (=
                   (FStar.IntegerIntervals.under @x0)
                   (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0)))
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(60,11-60,16)
                 (or
                  label_2
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(61,2-63,25)
                  (Valid
                   ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(61,2-63,25)
                   (Prims.hasEq U_zero (FStar.IntegerIntervals.under @x0)))))
                :qid @query.3)))
             :qid @query.2))
           (implies
            ;; def=FStar.Matrix.fsti(60,11-60,41); use=FStar.Matrix.fsti(61,2-63,25)
            (= (FStar.Matrix.get_i @x0 @x1 (FStar.Matrix.get_ij @x0 @x1 @x2 @x3)) @x2)
            ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(61,2-63,25)
            (and
             (implies
              ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(61,2-63,25)
              (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(59,57-59,58)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(61,2-63,25)
               (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(61,2-63,25)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.pos)
                 ;; def=FStar.IntegerIntervals.fst(47,12-47,13); use=FStar.Matrix.fsti(61,2-63,25)
                 (= @x1 @x5))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(61,2-63,25)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 (FStar.IntegerIntervals.interval_type (BoxInt 0) @x1))
                    ;; def=Prims.fst(556,34-556,40); use=FStar.Matrix.fsti(61,2-63,25)
                    (= (FStar.IntegerIntervals.under @x1) @x6)
                    ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Matrix.fsti(61,2-63,25)
                    (=
                     (FStar.IntegerIntervals.under @x1)
                     (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x1)))
                   ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(60,74-60,75)
                   (or
                    label_4
                    ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(61,2-63,25)
                    (Valid
                     ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(61,2-63,25)
                     (Prims.hasEq U_zero (FStar.IntegerIntervals.under @x1)))))
                  :qid @query.5)))
               :qid @query.4))))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(61,2-63,25)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_5 (HasType @x5 Prims.unit))
               ;; def=FStar.Matrix.fsti(60,11-60,41); use=FStar.Matrix.fsti(61,2-63,25)
               (or
                label_6
                ;; def=FStar.Matrix.fsti(60,11-60,41); use=FStar.Matrix.fsti(61,2-63,25)
                (= (FStar.Matrix.get_i @x0 @x1 (FStar.Matrix.get_ij @x0 @x1 @x2 @x3)) @x2))
               ;; def=FStar.Matrix.fsti(60,45-60,75); use=FStar.Matrix.fsti(61,2-63,25)
               (or
                label_7
                ;; def=FStar.Matrix.fsti(60,45-60,75); use=FStar.Matrix.fsti(61,2-63,25)
                (= (FStar.Matrix.get_j @x0 @x1 (FStar.Matrix.get_ij @x0 @x1 @x2 @x3)) @x3)))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(61,2-63,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(61,2-63,25)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(61,2-63,25)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(61,2-63,25)
                (ApplyTT @x4 @x5)))
             :qid @query.7)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(61,2-61,41)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=FStar.Matrix.fsti(45,10-45,29); use=FStar.Matrix.fsti(61,2-61,41)
              (<
               (BoxInt_proj_0 (Prims.op_Addition (Prims.op_Star @x2 @x1) @x3))
               (BoxInt_proj_0 (Prims.op_Star @x0 @x1))))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(62,5-62,19)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 Prims.unit)
                 ;; def=FStar.Math.Lemmas.fsti(193,51-193,76); use=FStar.Matrix.fsti(62,5-62,19)
                 (=
                  (Prims.op_Modulus (Prims.op_Addition @x3 (Prims.op_Star @x2 @x1)) @x1)
                  (Prims.op_Modulus @x3 @x1)))
                ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(63,5-63,19)
                (forall ((@x7 Term))
                 (! (implies
                   (and
                    (HasType @x7 Prims.unit)
                    ;; def=FStar.Math.Lemmas.fsti(195,51-195,80); use=FStar.Matrix.fsti(63,5-63,19)
                    (=
                     (Prims.op_Division (Prims.op_Addition @x3 (Prims.op_Star @x2 @x1)) @x1)
                     (Prims.op_Addition (Prims.op_Division @x3 @x1) @x2)))
                   ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(63,5-63,19)
                   (Valid
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(63,5-63,19)
                    (ApplyTT @x4 @x7)))
                  :qid @query.10)))
               :qid @query.9)))
            :qid @query.8)))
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

; QUERY ID: (FStar.Matrix.consistency_of_i_j, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos).
;   (m > 0 ==> m >= 0) /\
;   (forall (i: FStar.IntegerIntervals.under m).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let consistency_of_i_j’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(61,2-63,25)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(59,44-59,45)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(61,2-63,25)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (FStar.IntegerIntervals.under @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(61,2-63,25)
           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(59,57-59,58)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(61,2-63,25)
           (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.consistency_of_i_j, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
 (! ;; def=FStar.Matrix.fsti(68,4-68,58); use=FStar.Matrix.fsti(68,61-68,63)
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
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos) (ij: FStar.IntegerIntervals.under (m * n)).
;   (forall (_: Prims.squash Prims.l_True). (* - Could not prove post-condition *) m * n >= 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Matrix.get_ij m n (FStar.Matrix.get_i m n ij) (FStar.Matrix.get_j m n ij) == ij ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let consistency_of_ij’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Matrix.fsti(68,61-68,63); use=FStar.Matrix.fsti(68,61-68,63)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(68,11-68,17)
          (or
           label_1
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(68,61-68,63)
           (>= (BoxInt_proj_0 (Prims.op_Star @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(68,61-68,63)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_2 (HasType @x4 Prims.unit))
               ;; def=FStar.Matrix.fsti(68,10-68,58); use=FStar.Matrix.fsti(68,61-68,63)
               (or
                label_3
                ;; def=FStar.Matrix.fsti(68,10-68,58); use=FStar.Matrix.fsti(68,61-68,63)
                (=
                 (FStar.Matrix.get_ij
                  @x0
                  @x1
                  (FStar.Matrix.get_i @x0 @x1 @x2)
                  (FStar.Matrix.get_j @x0 @x1 @x2))
                 @x2)))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(68,61-68,63)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(68,61-68,63)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(68,61-68,63)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(68,61-68,63)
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

; QUERY ID: (FStar.Matrix.consistency_of_ij, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.int *) m * n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let consistency_of_ij’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(67,44-67,49)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(68,61-68,63)
       (>= (BoxInt_proj_0 (Prims.op_Star @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.consistency_of_ij, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos) (ij: FStar.IntegerIntervals.under (m * n)).
;   n * m >= 0 /\
;   (forall (pure_result: Prims.unit).
;       FStar.Matrix.get_j m n ij * m + FStar.Matrix.get_i m n ij < n * m ==>
;       FStar.IntegerIntervals.interval_condition 0
;         (n * m)
;         (FStar.Matrix.get_j m n ij * m + FStar.Matrix.get_i m n ij))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let transpose_ji’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))
      ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(71,54-72,41)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(71,54-71,59)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(72,2-73,35)
        (>= (BoxInt_proj_0 (Prims.op_Star @x1 @x0)) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(72,2-72,41)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.Matrix.fsti(45,10-45,29); use=FStar.Matrix.fsti(72,2-72,41)
           (<
            (BoxInt_proj_0
             (Prims.op_Addition
              (Prims.op_Star (FStar.Matrix.get_j @x0 @x1 @x2) @x0)
              (FStar.Matrix.get_i @x0 @x1 @x2)))
            (BoxInt_proj_0 (Prims.op_Star @x1 @x0))))
          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(73,2-73,35)
          (or
           label_2
           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(73,2-73,35)
           (BoxBool_proj_0
            (FStar.IntegerIntervals.interval_condition
             (BoxInt 0)
             (Prims.op_Star @x1 @x0)
             (Prims.op_Addition
              (Prims.op_Star (FStar.Matrix.get_j @x0 @x1 @x2) @x0)
              (FStar.Matrix.get_i @x0 @x1 @x2))))))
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

; QUERY ID: (FStar.Matrix.transpose_ji, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.int *) m * n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let transpose_ji’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(71,39-71,44)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(72,2-73,35)
       (>= (BoxInt_proj_0 (Prims.op_Star @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.transpose_ji, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Equality (Term Term Term) Term)
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
 (! ;; def=FStar.Matrix.fsti(77,4-77,42); use=FStar.Matrix.fsti(77,45-77,68)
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
; Encoding query formula : forall (m: Prims.pos) (i: FStar.IntegerIntervals.under m) (j: Prims.nat).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (m > 0 ==> m <> 0) /\ ((j * m + i) % m = i ==> m > 0 ==> m <> 0)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (j * m + i) % m = i && (j * m + i) / m = j ==> p pure_result) ==>
;       (forall (pure_result: Prims.unit). (i + j * m) % m = i % m ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let indices_transpose_lemma’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.IntegerIntervals.under @x0))
       (HasType @x2 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Matrix.fsti(77,45-77,68); use=FStar.Matrix.fsti(77,45-77,68)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=FStar.Matrix.fsti(76,29-77,24); use=FStar.Matrix.fsti(77,45-77,68)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(77,45-77,68)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(648,22-648,28); use=FStar.Matrix.fsti(77,20-77,21)
            (or
             label_1
             ;; def=Prims.fst(648,22-648,28); use=FStar.Matrix.fsti(77,45-77,68)
             (not (= @x0 (BoxInt 0)))))
           (implies
            (and
             ;; def=FStar.Matrix.fsti(77,11-77,24); use=FStar.Matrix.fsti(77,45-77,68)
             (= (Prims.op_Modulus (Prims.op_Addition (Prims.op_Star @x2 @x0) @x1) @x0) @x1)
             ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(77,45-77,68)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
            ;; def=Prims.fst(648,22-648,28); use=FStar.Matrix.fsti(77,37-77,38)
            (or
             label_2
             ;; def=Prims.fst(648,22-648,28); use=FStar.Matrix.fsti(77,45-77,68)
             (not (= @x0 (BoxInt 0)))))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(77,45-77,68)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_3 (HasType @x4 Prims.unit))
               (or
                label_4
                (BoxBool_proj_0
                 (Prims.op_Equality
                  Prims.int
                  (Prims.op_Modulus (Prims.op_Addition (Prims.op_Star @x2 @x0) @x1) @x0)
                  @x1)))
               (or
                label_5
                (BoxBool_proj_0
                 (Prims.op_Equality
                  Prims.int
                  (Prims.op_Division (Prims.op_Addition (Prims.op_Star @x2 @x0) @x1) @x0)
                  @x2))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(77,45-77,68)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(77,45-77,68)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(77,45-77,68)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(77,45-77,68)
                (ApplyTT @x3 @x4)))
             :qid @query.3)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(77,45-77,68)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=FStar.Math.Lemmas.fsti(193,51-193,76); use=FStar.Matrix.fsti(77,48-77,62)
              (=
               (Prims.op_Modulus (Prims.op_Addition @x1 (Prims.op_Star @x2 @x0)) @x0)
               (Prims.op_Modulus @x1 @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(77,45-77,68)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(77,45-77,68)
              (ApplyTT @x3 @x4)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Matrix.indices_transpose_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) m > 0 ==> m >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let indices_transpose_lemma’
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
      (and
       (HasType @x0 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(77,45-77,68)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(76,47-76,48)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(77,45-77,68)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.indices_transpose_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Matrix.transpose_ji (Term Term Term) Term)
; Equation for FStar.Matrix.transpose_ji
;;; Fact-ids: Name FStar.Matrix.transpose_ji; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(71,4-71,16); use=FStar.Matrix.fsti(71,4-71,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Matrix.transpose_ji @x0 @x1 @x2)
     (Prims.op_Addition
      (Prims.op_Star (FStar.Matrix.get_j @x0 @x1 @x2) @x0)
      (FStar.Matrix.get_i @x0 @x1 @x2)))
    :pattern ((FStar.Matrix.transpose_ji @x0 @x1 @x2))
    :qid equation_FStar.Matrix.transpose_ji))
  :named equation_FStar.Matrix.transpose_ji))
; free var typing
;;; Fact-ids: Name FStar.Matrix.transpose_ji; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(71,4-71,16); use=FStar.Matrix.fsti(71,4-71,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))
     (HasType
      (FStar.Matrix.transpose_ji @x0 @x1 @x2)
      (FStar.IntegerIntervals.under (Prims.op_Star @x1 @x0))))
    :pattern ((FStar.Matrix.transpose_ji @x0 @x1 @x2))
    :qid typing_FStar.Matrix.transpose_ji))
  :named typing_FStar.Matrix.transpose_ji))
(push) ;; push{1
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
 (! ;; def=FStar.Matrix.fsti(81,4-81,55); use=FStar.Matrix.fsti(82,2-82,57)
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
(declare-fun Tm_refine_de06fc99a7a8abb69df825cfecb75858 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Matrix.fsti(82,2-82,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_de06fc99a7a8abb69df825cfecb75858 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_de06fc99a7a8abb69df825cfecb75858 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_de06fc99a7a8abb69df825cfecb75858))
  :named refinement_kinding_Tm_refine_de06fc99a7a8abb69df825cfecb75858))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Matrix.fsti(82,2-82,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_de06fc99a7a8abb69df825cfecb75858 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.IntegerIntervals.fst(35,53-35,77); use=FStar.Matrix.fsti(82,2-82,57)
      (BoxBool_proj_0
       (FStar.IntegerIntervals.interval_condition (BoxInt 0) (Prims.op_Star @x2 @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_de06fc99a7a8abb69df825cfecb75858 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_de06fc99a7a8abb69df825cfecb75858))
  :named refinement_interpretation_Tm_refine_de06fc99a7a8abb69df825cfecb75858))
; haseq for Tm_refine_de06fc99a7a8abb69df825cfecb75858
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Matrix.fsti(82,2-82,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_de06fc99a7a8abb69df825cfecb75858 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_de06fc99a7a8abb69df825cfecb75858 @x0 @x1))))
    :qid haseqTm_refine_de06fc99a7a8abb69df825cfecb75858))
  :named haseqTm_refine_de06fc99a7a8abb69df825cfecb75858))
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos) (ij: FStar.IntegerIntervals.under (m * n)).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       m * n >= 0 /\
;       (forall (return_val: Prims.nat).
;           return_val == m * n ==>
;           (forall (any_result: FStar.IntegerIntervals.interval_type 0 (m * n)).
;               FStar.IntegerIntervals.under (m * n) == any_result ==>
;               FStar.IntegerIntervals.under (m * n) ==
;               t:
;               Prims.int{FStar.IntegerIntervals.interval_condition 0 (m * n) t} ==>
;               Prims.hasEq (FStar.IntegerIntervals.under (m * n))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Matrix.transpose_ji n m (FStar.Matrix.transpose_ji m n ij) = ij ==> p pure_result) ==>
;       (FStar.IntegerIntervals.interval_condition 0 n (FStar.Matrix.get_j m n ij) ==>
;         FStar.Matrix.get_j m n ij >= 0) /\
;       (forall (return_val: Prims.nat).
;           return_val == FStar.Matrix.get_j m n ij ==>
;           (forall (pure_result: Prims.unit).
;               (FStar.Matrix.get_j m n ij * m + FStar.Matrix.get_i m n ij) % m =
;               FStar.Matrix.get_i m n ij &&
;               (FStar.Matrix.get_j m n ij * m + FStar.Matrix.get_i m n ij) / m =
;               FStar.Matrix.get_j m n ij ==>
;               p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ji_is_transpose_of_ij’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Matrix.fsti(82,2-82,57); use=FStar.Matrix.fsti(82,2-82,57)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(82,2-82,57)
          (and
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(81,11-81,23)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(82,2-82,57)
            (>= (BoxInt_proj_0 (Prims.op_Star @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fsti(82,2-82,57)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.nat)
               ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fsti(82,2-82,57)
               (= @x4 (Prims.op_Star @x0 @x1)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(82,2-82,57)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType
                   @x5
                   (FStar.IntegerIntervals.interval_type (BoxInt 0) (Prims.op_Star @x0 @x1)))
                  ;; def=Prims.fst(556,34-556,40); use=FStar.Matrix.fsti(82,2-82,57)
                  (= (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1)) @x5)
                  ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Matrix.fsti(82,2-82,57)
                  (=
                   (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))
                   (Tm_refine_de06fc99a7a8abb69df825cfecb75858 @x0 @x1)))
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(81,11-81,23)
                 (or
                  label_2
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(82,2-82,57)
                  (Valid
                   ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(82,2-82,57)
                   (Prims.hasEq U_zero (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(82,2-82,57)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_3 (HasType @x4 Prims.unit))
               ;; def=FStar.Matrix.fsti(81,10-81,55); use=FStar.Matrix.fsti(82,2-82,57)
               (or
                label_4
                ;; def=FStar.Matrix.fsti(81,10-81,55); use=FStar.Matrix.fsti(82,2-82,57)
                (= (FStar.Matrix.transpose_ji @x1 @x0 (FStar.Matrix.transpose_ji @x0 @x1 @x2)) @x2)))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(82,2-82,57)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(82,2-82,57)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(82,2-82,57)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(82,2-82,57)
                (ApplyTT @x3 @x4)))
             :qid @query.5)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(82,2-82,57)
          (and
           (implies
            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(82,43-82,57)
            (BoxBool_proj_0
             (FStar.IntegerIntervals.interval_condition
              (BoxInt 0)
              @x1
              (FStar.Matrix.get_j @x0 @x1 @x2)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(82,43-82,57)
            (or
             label_5
             ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(82,43-82,57)
             (>= (BoxInt_proj_0 (FStar.Matrix.get_j @x0 @x1 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fsti(82,2-82,57)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.nat)
               ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fsti(82,2-82,57)
               (= @x4 (FStar.Matrix.get_j @x0 @x1 @x2)))
              ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(82,2-82,25)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.unit)
                  (BoxBool_proj_0
                   (Prims.op_Equality
                    Prims.int
                    (Prims.op_Modulus
                     (Prims.op_Addition
                      (Prims.op_Star (FStar.Matrix.get_j @x0 @x1 @x2) @x0)
                      (FStar.Matrix.get_i @x0 @x1 @x2))
                     @x0)
                    (FStar.Matrix.get_i @x0 @x1 @x2)))
                  (BoxBool_proj_0
                   (Prims.op_Equality
                    Prims.int
                    (Prims.op_Division
                     (Prims.op_Addition
                      (Prims.op_Star (FStar.Matrix.get_j @x0 @x1 @x2) @x0)
                      (FStar.Matrix.get_i @x0 @x1 @x2))
                     @x0)
                    (FStar.Matrix.get_j @x0 @x1 @x2))))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(82,2-82,25)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(82,2-82,25)
                  (ApplyTT @x3 @x5)))
                :qid @query.7)))
             :qid @query.6))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Matrix.ji_is_transpose_of_ij, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.int *) m * n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let ji_is_transpose_of_ij’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(80,48-80,53)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(82,2-82,57)
       (>= (BoxInt_proj_0 (Prims.op_Star @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.ji_is_transpose_of_ij, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
 (! ;; def=FStar.Matrix.fsti(85,48-87,54); use=FStar.Matrix.fsti(88,4-89,59)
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
(declare-fun Tm_refine_6959ac18c29651968b9d17a7c939bd69 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Matrix.fsti(88,4-89,59)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6959ac18c29651968b9d17a7c939bd69))
  :named refinement_kinding_Tm_refine_6959ac18c29651968b9d17a7c939bd69))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Matrix.fsti(88,4-89,59)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.IntegerIntervals.fst(35,53-35,77); use=FStar.Matrix.fsti(88,4-89,59)
      (BoxBool_proj_0 (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x2)))
    :qid refinement_interpretation_Tm_refine_6959ac18c29651968b9d17a7c939bd69))
  :named refinement_interpretation_Tm_refine_6959ac18c29651968b9d17a7c939bd69))
; haseq for Tm_refine_6959ac18c29651968b9d17a7c939bd69
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.Matrix.fsti(88,4-89,59)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0))))
    :qid haseqTm_refine_6959ac18c29651968b9d17a7c939bd69))
  :named haseqTm_refine_6959ac18c29651968b9d17a7c939bd69))

; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos) (ij: FStar.IntegerIntervals.under (m * n)).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (m > 0 ==> m >= 0) /\
;       (forall (any_result: Prims.pos).
;           m == any_result ==>
;           (forall (any_result: FStar.IntegerIntervals.interval_type 0 m).
;               FStar.IntegerIntervals.under m == any_result ==>
;               FStar.IntegerIntervals.under m ==
;               t:
;               Prims.int{FStar.IntegerIntervals.interval_condition 0 m t} ==>
;               Prims.hasEq (FStar.IntegerIntervals.under m))) /\
;       (FStar.Matrix.get_j n m (FStar.Matrix.transpose_ji m n ij) = FStar.Matrix.get_i m n ij ==>
;         (n > 0 ==> n >= 0) /\
;         (forall (any_result: Prims.pos).
;             n == any_result ==>
;             (forall (any_result: FStar.IntegerIntervals.interval_type 0 n).
;                 FStar.IntegerIntervals.under n == any_result ==>
;                 FStar.IntegerIntervals.under n ==
;                 t:
;                 Prims.int{FStar.IntegerIntervals.interval_condition 0 n t} ==>
;                 Prims.hasEq (FStar.IntegerIntervals.under n))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Matrix.get_j n m (FStar.Matrix.transpose_ji m n ij) = FStar.Matrix.get_i m n ij /\
;           FStar.Matrix.get_i n m (FStar.Matrix.transpose_ji m n ij) = FStar.Matrix.get_j m n ij ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           FStar.Matrix.get_ij m n (FStar.Matrix.get_i m n ij) (FStar.Matrix.get_j m n ij) == ij ==>
;           (FStar.IntegerIntervals.interval_condition 0 n (FStar.Matrix.get_j m n ij) ==>
;             FStar.Matrix.get_j m n ij >= 0) /\
;           (forall (return_val: Prims.nat).
;               return_val == FStar.Matrix.get_j m n ij ==>
;               (forall (pure_result: Prims.unit).
;                   (FStar.Matrix.get_j m n ij * m + FStar.Matrix.get_i m n ij) % m =
;                   FStar.Matrix.get_i m n ij &&
;                   (FStar.Matrix.get_j m n ij * m + FStar.Matrix.get_i m n ij) / m =
;                   FStar.Matrix.get_j m n ij ==>
;                   p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let dual_indices’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Matrix.fsti(88,4-89,59); use=FStar.Matrix.fsti(88,4-89,59)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(88,4-89,59)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(88,4-89,59)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(86,14-86,15)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(88,4-89,59)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(88,4-89,59)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.pos)
               ;; def=FStar.IntegerIntervals.fst(47,12-47,13); use=FStar.Matrix.fsti(88,4-89,59)
               (= @x0 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(88,4-89,59)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.IntegerIntervals.interval_type (BoxInt 0) @x0))
                  ;; def=Prims.fst(556,34-556,40); use=FStar.Matrix.fsti(88,4-89,59)
                  (= (FStar.IntegerIntervals.under @x0) @x5)
                  ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Matrix.fsti(88,4-89,59)
                  (=
                   (FStar.IntegerIntervals.under @x0)
                   (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x0)))
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(86,6-86,11)
                 (or
                  label_2
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(88,4-89,59)
                  (Valid
                   ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(88,4-89,59)
                   (Prims.hasEq U_zero (FStar.IntegerIntervals.under @x0)))))
                :qid @query.3)))
             :qid @query.2))
           (implies
            ;; def=FStar.Matrix.fsti(86,5-86,53); use=FStar.Matrix.fsti(88,4-89,59)
            (=
             (FStar.Matrix.get_j @x1 @x0 (FStar.Matrix.transpose_ji @x0 @x1 @x2))
             (FStar.Matrix.get_i @x0 @x1 @x2))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(88,4-89,59)
            (and
             (implies
              ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(88,4-89,59)
              (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(87,48-87,49)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(88,4-89,59)
               (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(88,4-89,59)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.pos)
                 ;; def=FStar.IntegerIntervals.fst(47,12-47,13); use=FStar.Matrix.fsti(88,4-89,59)
                 (= @x1 @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(88,4-89,59)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (FStar.IntegerIntervals.interval_type (BoxInt 0) @x1))
                    ;; def=Prims.fst(556,34-556,40); use=FStar.Matrix.fsti(88,4-89,59)
                    (= (FStar.IntegerIntervals.under @x1) @x5)
                    ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.Matrix.fsti(88,4-89,59)
                    (=
                     (FStar.IntegerIntervals.under @x1)
                     (Tm_refine_6959ac18c29651968b9d17a7c939bd69 @x1)))
                   ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(87,40-87,45)
                   (or
                    label_4
                    ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(88,4-89,59)
                    (Valid
                     ;; def=Prims.fst(90,23-90,30); use=FStar.Matrix.fsti(88,4-89,59)
                     (Prims.hasEq U_zero (FStar.IntegerIntervals.under @x1)))))
                  :qid @query.5)))
               :qid @query.4))))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(88,4-89,59)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_5 (HasType @x4 Prims.unit))
               ;; def=FStar.Matrix.fsti(86,5-86,53); use=FStar.Matrix.fsti(88,4-89,59)
               (or
                label_6
                ;; def=FStar.Matrix.fsti(86,5-86,53); use=FStar.Matrix.fsti(88,4-89,59)
                (=
                 (FStar.Matrix.get_j @x1 @x0 (FStar.Matrix.transpose_ji @x0 @x1 @x2))
                 (FStar.Matrix.get_i @x0 @x1 @x2)))
               ;; def=FStar.Matrix.fsti(87,5-87,53); use=FStar.Matrix.fsti(88,4-89,59)
               (or
                label_7
                ;; def=FStar.Matrix.fsti(87,5-87,53); use=FStar.Matrix.fsti(88,4-89,59)
                (=
                 (FStar.Matrix.get_i @x1 @x0 (FStar.Matrix.transpose_ji @x0 @x1 @x2))
                 (FStar.Matrix.get_j @x0 @x1 @x2))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(88,4-89,59)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(88,4-89,59)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(88,4-89,59)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(88,4-89,59)
                (ApplyTT @x3 @x4)))
             :qid @query.7)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(88,4-88,21)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=FStar.Matrix.fsti(68,10-68,58); use=FStar.Matrix.fsti(88,4-88,21)
              (=
               (FStar.Matrix.get_ij
                @x0
                @x1
                (FStar.Matrix.get_i @x0 @x1 @x2)
                (FStar.Matrix.get_j @x0 @x1 @x2))
               @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(88,4-89,59)
             (and
              (implies
               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(89,45-89,59)
               (BoxBool_proj_0
                (FStar.IntegerIntervals.interval_condition
                 (BoxInt 0)
                 @x1
                 (FStar.Matrix.get_j @x0 @x1 @x2)))
               ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(89,45-89,59)
               (or
                label_8
                ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(89,45-89,59)
                (>= (BoxInt_proj_0 (FStar.Matrix.get_j @x0 @x1 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fsti(88,4-89,59)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.nat)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fsti(88,4-89,59)
                  (= @x5 (FStar.Matrix.get_j @x0 @x1 @x2)))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fsti(89,4-89,27)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.unit)
                     (BoxBool_proj_0
                      (Prims.op_Equality
                       Prims.int
                       (Prims.op_Modulus
                        (Prims.op_Addition
                         (Prims.op_Star (FStar.Matrix.get_j @x0 @x1 @x2) @x0)
                         (FStar.Matrix.get_i @x0 @x1 @x2))
                        @x0)
                       (FStar.Matrix.get_i @x0 @x1 @x2)))
                     (BoxBool_proj_0
                      (Prims.op_Equality
                       Prims.int
                       (Prims.op_Division
                        (Prims.op_Addition
                         (Prims.op_Star (FStar.Matrix.get_j @x0 @x1 @x2) @x0)
                         (FStar.Matrix.get_i @x0 @x1 @x2))
                        @x0)
                       (FStar.Matrix.get_j @x0 @x1 @x2))))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(89,4-89,27)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fsti(89,4-89,27)
                     (ApplyTT @x3 @x6)))
                   :qid @query.10)))
                :qid @query.9))))
            :qid @query.8)))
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

; QUERY ID: (FStar.Matrix.dual_indices, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.int *) m * n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let dual_indices’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(85,39-85,44)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(88,4-89,59)
       (>= (BoxInt_proj_0 (Prims.op_Star @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.dual_indices, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Matrix.matrix (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_c5494133ebeeaeb6939645c40bf85e62 (Universe Term Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Equation for FStar.Matrix.matrix
;;; Fact-ids: Name FStar.Matrix.matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(51,5-51,11); use=FStar.Matrix.fst(51,5-51,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Matrix.matrix @u0 @x1 @x2 @x3)
     (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u0 @x1 @x2 @x3))
    :pattern ((FStar.Matrix.matrix @u0 @x1 @x2 @x3))
    :qid equation_FStar.Matrix.matrix))
  :named equation_FStar.Matrix.matrix))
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
; haseq for Tm_refine_c5494133ebeeaeb6939645c40bf85e62
;;; Fact-ids: Name FStar.Matrix.matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(51,20-51,52); use=FStar.Matrix.fst(51,20-51,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c5494133ebeeaeb6939645c40bf85e62))
  :named haseqTm_refine_c5494133ebeeaeb6939645c40bf85e62))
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
;;; Fact-ids: Name FStar.Matrix.matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(51,20-51,52); use=FStar.Matrix.fst(51,20-51,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Matrix.fst(51,33-51,50); use=FStar.Matrix.fst(51,33-51,50)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (Prims.op_Star @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c5494133ebeeaeb6939645c40bf85e62))
  :named refinement_interpretation_Tm_refine_c5494133ebeeaeb6939645c40bf85e62))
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
;;; Fact-ids: Name FStar.Matrix.matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(51,20-51,52); use=FStar.Matrix.fst(51,20-51,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c5494133ebeeaeb6939645c40bf85e62))
  :named refinement_kinding_Tm_refine_c5494133ebeeaeb6939645c40bf85e62))
; free var typing
;;; Fact-ids: Name FStar.Matrix.matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(51,5-51,11); use=FStar.Matrix.fst(51,5-51,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.pos) (HasType @x3 Prims.pos))
     (HasType (FStar.Matrix.matrix @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :pattern ((FStar.Matrix.matrix @u0 @x1 @x2 @x3))
    :qid typing_FStar.Matrix.matrix))
  :named typing_FStar.Matrix.matrix))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___120 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (c: Type) (m: Prims.pos) (n: Prims.pos) (mx: FStar.Matrix.matrix c m n).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (s: FStar.Seq.Base.seq c).
;     FStar.Seq.Base.length s = m * n ==>
;     m * n >= 0 /\
;     (forall (return_val: Prims.nat).
;         return_val == m * n ==>
;         (forall (any_result: FStar.IntegerIntervals.interval_type 0 (m * n)).
;             FStar.IntegerIntervals.under (m * n) == any_result ==>
;             (forall (return_val: FStar.IntegerIntervals.interval_type 0 (m * n)).
;                 return_val == FStar.IntegerIntervals.under (m * n) ==>
;                 FStar.IntegerIntervals.under (m * n) == return_val ==>
;                 m * n >= 0 /\
;                 (forall (ij: FStar.IntegerIntervals.under (m * n)).
;                     (FStar.IntegerIntervals.interval_condition 0 (m * n) ij ==>
;                       ij >= 0 /\ ij < FStar.Seq.Base.length s) /\
;                     (forall (any_result: FStar.IntegerIntervals.under (m * n)).
;                         ij == any_result ==>
;                         (forall (any_result: c).
;                             FStar.Seq.Base.index s ij == any_result ==>
;                             FStar.IntegerIntervals.interval_condition 0
;                               (m * n)
;                               (FStar.Matrix.get_ij m
;                                   n
;                                   (FStar.Matrix.get_i m n ij)
;                                   (FStar.Matrix.get_j m n ij)) ==>
;                             FStar.Matrix.get_ij m
;                               n
;                               (FStar.Matrix.get_i m n ij)
;                               (FStar.Matrix.get_j m n ij) >=
;                             0 /\
;                             FStar.Matrix.get_ij m
;                               n
;                               (FStar.Matrix.get_i m n ij)
;                               (FStar.Matrix.get_j m n ij) <
;                             FStar.Seq.Base.length s))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Matrix.seq_of_matrix’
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
   ;; def=FStar.Matrix.fsti(92,0-96,4); use=FStar.Matrix.fsti(92,0-96,4)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___120))
       (HasType @x1 Prims.pos)
       (HasType @x2 Prims.pos)
       (HasType @x3 (FStar.Matrix.matrix uu___120 @x0 @x1 @x2)))
      ;; def=FStar.Matrix.fsti(92,25-96,4); use=FStar.Matrix.fsti(92,25-96,4)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.Seq.Base.seq uu___120 @x0))
          ;; def=FStar.Matrix.fsti(94,4-94,19); use=FStar.Matrix.fsti(94,4-94,19)
          (= (FStar.Seq.Base.length uu___120 @x0 @x4) (Prims.op_Star @x1 @x2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(94,4-95,102)
         (and
          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(95,23-95,28)
          (or
           label_1
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(95,23-95,28)
           (>= (BoxInt_proj_0 (Prims.op_Star @x1 @x2)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fsti(94,4-95,102)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fsti(94,4-95,102)
              (= @x5 (Prims.op_Star @x1 @x2)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(94,4-95,102)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType
                  @x6
                  (FStar.IntegerIntervals.interval_type (BoxInt 0) (Prims.op_Star @x1 @x2)))
                 ;; def=FStar.IntegerIntervals.fst(38,27-38,44); use=FStar.Matrix.fsti(95,17-95,28)
                 (= (FStar.IntegerIntervals.under (Prims.op_Star @x1 @x2)) @x6))
                ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fsti(94,4-95,102)
                (forall ((@x7 Term))
                 (! (implies
                   (and
                    (HasType
                     @x7
                     (FStar.IntegerIntervals.interval_type (BoxInt 0) (Prims.op_Star @x1 @x2)))
                    ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fsti(94,4-95,102)
                    (= @x7 (FStar.IntegerIntervals.under (Prims.op_Star @x1 @x2)))
                    ;; def=Prims.fst(264,22-264,23); use=FStar.Matrix.fsti(94,4-95,102)
                    (= (FStar.IntegerIntervals.under (Prims.op_Star @x1 @x2)) @x7))
                   ;; def=FStar.Matrix.fsti(94,4-95,102); use=FStar.Matrix.fsti(94,4-95,102)
                   (and
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(95,23-95,28)
                    (or
                     label_2
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(95,23-95,28)
                     (>= (BoxInt_proj_0 (Prims.op_Star @x1 @x2)) (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=FStar.Matrix.fsti(94,4-95,102); use=FStar.Matrix.fsti(94,4-95,102)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 (FStar.IntegerIntervals.under (Prims.op_Star @x1 @x2)))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(95,4-95,102)
                       (and
                        (implies
                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(95,42-95,44)
                         (BoxBool_proj_0
                          (FStar.IntegerIntervals.interval_condition
                           (BoxInt 0)
                           (Prims.op_Star @x1 @x2)
                           @x8))
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(95,42-95,44)
                         (and
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(95,42-95,44)
                          (or
                           label_3
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(95,42-95,44)
                           (>= (BoxInt_proj_0 @x8) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(95,42-95,44)
                          (or
                           label_4
                           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(95,42-95,44)
                           (<
                            (BoxInt_proj_0 @x8)
                            (BoxInt_proj_0 (FStar.Seq.Base.length uu___120 @x0 @x4))))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(95,4-95,102)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType @x9 (FStar.IntegerIntervals.under (Prims.op_Star @x1 @x2)))
                            ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Matrix.fsti(95,4-95,102)
                            (= @x8 @x9))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(95,4-95,102)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType @x10 @x0)
                               ;; def=Prims.fst(160,41-160,42); use=FStar.Matrix.fsti(95,4-95,102)
                               (= (FStar.Seq.Base.index uu___120 @x0 @x4 @x8) @x10)
                               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(95,59-95,101)
                               (BoxBool_proj_0
                                (FStar.IntegerIntervals.interval_condition
                                 (BoxInt 0)
                                 (Prims.op_Star @x1 @x2)
                                 (FStar.Matrix.get_ij
                                  @x1
                                  @x2
                                  (FStar.Matrix.get_i @x1 @x2 @x8)
                                  (FStar.Matrix.get_j @x1 @x2 @x8)))))
                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(95,59-95,101)
                              (and
                               ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(95,59-95,101)
                               (or
                                label_5
                                ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(95,59-95,101)
                                (>=
                                 (BoxInt_proj_0
                                  (FStar.Matrix.get_ij
                                   @x1
                                   @x2
                                   (FStar.Matrix.get_i @x1 @x2 @x8)
                                   (FStar.Matrix.get_j @x1 @x2 @x8)))
                                 (BoxInt_proj_0 (BoxInt 0))))
                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(95,59-95,101)
                               (or
                                label_6
                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(95,59-95,101)
                                (<
                                 (BoxInt_proj_0
                                  (FStar.Matrix.get_ij
                                   @x1
                                   @x2
                                   (FStar.Matrix.get_i @x1 @x2 @x8)
                                   (FStar.Matrix.get_j @x1 @x2 @x8)))
                                 (BoxInt_proj_0 (FStar.Seq.Base.length uu___120 @x0 @x4))))))
                             :qid @query.7)))
                          :qid @query.6))))
                      :qid @query.5))))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2))))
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

; QUERY ID: (FStar.Matrix.seq_of_matrix, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___120 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (c: Type) (m: Prims.pos) (n: Prims.pos) (mx: FStar.Matrix.matrix c m n).
;   (* - Could not prove post-condition *)
;   FStar.Seq.Base.length mx = m * n ==>
;   FStar.Seq.Base.length mx = m * n /\
;   (forall (ij: FStar.IntegerIntervals.under (m * n)).
;       FStar.Seq.Base.index mx ij ==
;       FStar.Seq.Base.index mx
;         (FStar.Matrix.get_ij m n (FStar.Matrix.get_i m n ij) (FStar.Matrix.get_j m n ij)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let seq_of_matrix’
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
       (HasType @x0 (Tm_type uu___120))
       (HasType @x1 Prims.pos)
       (HasType @x2 Prims.pos)
       (HasType @x3 (FStar.Matrix.matrix uu___120 @x0 @x1 @x2))
       ;; def=FStar.Matrix.fst(51,33-51,50); use=FStar.Matrix.fst(53,32-53,34)
       (= (FStar.Seq.Base.length uu___120 @x0 @x3) (Prims.op_Star @x1 @x2)))
      ;; def=FStar.Matrix.fsti(94,4-95,102); use=FStar.Matrix.fst(53,32-53,34)
      (and
       ;; def=FStar.Matrix.fsti(94,4-94,19); use=FStar.Matrix.fst(53,32-53,34)
       (or
        label_1
        ;; def=FStar.Matrix.fsti(94,4-94,19); use=FStar.Matrix.fst(53,32-53,34)
        (= (FStar.Seq.Base.length uu___120 @x0 @x3) (Prims.op_Star @x1 @x2)))
       ;; def=FStar.Matrix.fsti(95,4-95,102); use=FStar.Matrix.fst(53,32-53,34)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (FStar.IntegerIntervals.under (Prims.op_Star @x1 @x2)))
          ;; def=FStar.Matrix.fsti(95,31-95,101); use=FStar.Matrix.fst(53,32-53,34)
          (or
           label_2
           ;; def=FStar.Matrix.fsti(95,31-95,101); use=FStar.Matrix.fst(53,32-53,34)
           (=
            (FStar.Seq.Base.index uu___120 @x0 @x3 @x4)
            (FStar.Seq.Base.index
             uu___120
             @x0
             @x3
             (FStar.Matrix.get_ij
              @x1
              @x2
              (FStar.Matrix.get_i @x1 @x2 @x4)
              (FStar.Matrix.get_j @x1 @x2 @x4))))))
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

; QUERY ID: (FStar.Matrix.seq_of_matrix, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Matrix.seq_of_matrix (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 (Universe Term Term Term) Term)
; Equation for FStar.Matrix.seq_of_matrix
;;; Fact-ids: Name FStar.Matrix.seq_of_matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(53,4-53,17); use=FStar.Matrix.fst(53,4-53,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Matrix.seq_of_matrix @u0 @x1 @x2 @x3 @x4) @x4)
    :pattern ((FStar.Matrix.seq_of_matrix @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Matrix.seq_of_matrix))
  :named equation_FStar.Matrix.seq_of_matrix))
; haseq for Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0
;;; Fact-ids: Name FStar.Matrix.seq_of_matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(93,2-96,4); use=FStar.Matrix.fst(53,4-53,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_bcdb054c1bdf0a6970243b8aab50e2d0))
  :named haseqTm_refine_bcdb054c1bdf0a6970243b8aab50e2d0))
; refinement_interpretation
;;; Fact-ids: Name FStar.Matrix.seq_of_matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(93,2-96,4); use=FStar.Matrix.fst(53,4-53,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Matrix.fsti(94,4-94,19); use=FStar.Matrix.fst(53,4-53,17)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (Prims.op_Star @x4 @x5))
      ;; def=FStar.Matrix.fsti(95,4-95,102); use=FStar.Matrix.fst(53,4-53,17)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (FStar.IntegerIntervals.under (Prims.op_Star @x4 @x5)))
         ;; def=FStar.Matrix.fsti(95,31-95,101); use=FStar.Matrix.fst(53,4-53,17)
         (=
          (FStar.Seq.Base.index @u2 @x3 @x1 @x6)
          (FStar.Seq.Base.index
           @u2
           @x3
           @x1
           (FStar.Matrix.get_ij
            @x4
            @x5
            (FStar.Matrix.get_i @x4 @x5 @x6)
            (FStar.Matrix.get_j @x4 @x5 @x6)))))
        :qid refinement_interpretation_Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0))
  :named refinement_interpretation_Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0))
; refinement kinding
;;; Fact-ids: Name FStar.Matrix.seq_of_matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(93,2-96,4); use=FStar.Matrix.fst(53,4-53,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0))
  :named refinement_kinding_Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0))
; free var typing
;;; Fact-ids: Name FStar.Matrix.seq_of_matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(53,4-53,17); use=FStar.Matrix.fst(53,4-53,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.pos)
      (HasType @x3 Prims.pos)
      (HasType @x4 (FStar.Matrix.matrix @u0 @x1 @x2 @x3)))
     (HasType
      (FStar.Matrix.seq_of_matrix @u0 @x1 @x2 @x3 @x4)
      (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Matrix.seq_of_matrix @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Matrix.seq_of_matrix))
  :named typing_FStar.Matrix.seq_of_matrix))
(push) ;; push{1
; universe local constant
(declare-fun uu___72 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (c: Type) (m: Prims.pos) (n: Prims.pos) (mx: FStar.Matrix.matrix c m n).
;     (m > 0 ==> m >= 0) /\
;     (forall (i: FStar.IntegerIntervals.under m).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (c: Type)
;     (m: Prims.pos)
;     (n: Prims.pos)
;     (mx: FStar.Matrix.matrix c m n)
;     (i: FStar.IntegerIntervals.under m)
;     (j: FStar.IntegerIntervals.under n).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (t: c).
;       (* - Subtyping check failed\n  - Expected type i: Prims.nat{i < FStar.Seq.Base.length (seq_of_matrix mx)}\n    got type FStar.IntegerIntervals.under (m * n) *)
;       FStar.IntegerIntervals.interval_condition 0 (m * n) (FStar.Matrix.get_ij m n i j) ==>
;       FStar.Matrix.get_ij m n i j >= 0 /\
;       FStar.Matrix.get_ij m n i j < FStar.Seq.Base.length (FStar.Matrix.seq_of_matrix mx))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Matrix.ijth’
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
   ;; def=FStar.Matrix.fsti(99,0-100,58); use=FStar.Matrix.fsti(99,0-100,58)
   (and
    ;; def=FStar.Matrix.fsti(99,0-100,58); use=FStar.Matrix.fsti(99,0-100,58)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___72))
        (HasType @x1 Prims.pos)
        (HasType @x2 Prims.pos)
        (HasType @x3 (FStar.Matrix.matrix uu___72 @x0 @x1 @x2)))
       ;; def=FStar.Matrix.fsti(99,0-100,58); use=FStar.Matrix.fsti(99,0-100,58)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(99,80-99,81)
         (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(99,80-99,81)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(99,80-99,81)
          (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Matrix.fsti(99,0-100,58); use=FStar.Matrix.fsti(99,0-100,58)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 (FStar.IntegerIntervals.under @x1))
            ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(99,96-99,97)
            (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(99,96-99,97)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(99,96-99,97)
            (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Matrix.fsti(99,0-100,58); use=FStar.Matrix.fsti(99,0-100,58)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___72))
        (HasType @x1 Prims.pos)
        (HasType @x2 Prims.pos)
        (HasType @x3 (FStar.Matrix.matrix uu___72 @x0 @x1 @x2))
        (HasType @x4 (FStar.IntegerIntervals.under @x1))
        (HasType @x5 (FStar.IntegerIntervals.under @x2)))
       ;; def=FStar.Matrix.fsti(99,15-100,58); use=FStar.Matrix.fsti(99,15-100,58)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 @x0)
           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(100,40-100,56)
           (BoxBool_proj_0
            (FStar.IntegerIntervals.interval_condition
             (BoxInt 0)
             (Prims.op_Star @x1 @x2)
             (FStar.Matrix.get_ij @x1 @x2 @x4 @x5))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(100,40-100,56)
          (and
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(100,40-100,56)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(100,40-100,56)
            (>= (BoxInt_proj_0 (FStar.Matrix.get_ij @x1 @x2 @x4 @x5)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(100,40-100,56)
           (or
            label_4
            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(100,40-100,56)
            (<
             (BoxInt_proj_0 (FStar.Matrix.get_ij @x1 @x2 @x4 @x5))
             (BoxInt_proj_0
              (FStar.Seq.Base.length
               uu___72
               @x0
               (FStar.Matrix.seq_of_matrix uu___72 @x0 @x1 @x2 @x3)))))))
         :qid @query.3)))
      :qid @query.2))))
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

; QUERY ID: (FStar.Matrix.ijth, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___72 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (c: Type)
;   (m: Prims.pos)
;   (n: Prims.pos)
;   (mx: FStar.Matrix.matrix c m n)
;   (i: FStar.IntegerIntervals.under m)
;   (j: FStar.IntegerIntervals.under n).
;   (* - Could not prove post-condition *)
;   (FStar.IntegerIntervals.interval_condition 0 (m * n) (FStar.Matrix.get_ij m n i j) ==>
;     FStar.Matrix.get_ij m n i j >= 0 /\ FStar.Matrix.get_ij m n i j < FStar.Seq.Base.length mx) /\
;   (forall (return_val: i: Prims.nat{i < FStar.Seq.Base.length mx}).
;       return_val == FStar.Matrix.get_ij m n i j ==>
;       (forall (any_result: c).
;           FStar.Seq.Base.index mx (FStar.Matrix.get_ij m n i j) == any_result ==>
;           FStar.Seq.Base.index mx (FStar.Matrix.get_ij m n i j) ==
;           FStar.Seq.Base.index (FStar.Matrix.seq_of_matrix mx) (FStar.Matrix.get_ij m n i j)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ijth’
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
       (HasType @x0 (Tm_type uu___72))
       (HasType @x1 Prims.pos)
       (HasType @x2 Prims.pos)
       (HasType @x3 (FStar.Matrix.matrix uu___72 @x0 @x1 @x2))
       (HasType @x4 (FStar.IntegerIntervals.under @x1))
       (HasType @x5 (FStar.IntegerIntervals.under @x2)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(55,27-55,55)
      (and
       (implies
        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(55,39-55,55)
        (BoxBool_proj_0
         (FStar.IntegerIntervals.interval_condition
          (BoxInt 0)
          (Prims.op_Star @x1 @x2)
          (FStar.Matrix.get_ij @x1 @x2 @x4 @x5)))
        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(55,39-55,55)
        (and
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(55,39-55,55)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(55,39-55,55)
          (>= (BoxInt_proj_0 (FStar.Matrix.get_ij @x1 @x2 @x4 @x5)) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(55,39-55,55)
         (or
          label_2
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(55,39-55,55)
          (<
           (BoxInt_proj_0 (FStar.Matrix.get_ij @x1 @x2 @x4 @x5))
           (BoxInt_proj_0 (FStar.Seq.Base.length uu___72 @x0 @x3))))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(55,27-55,55)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___72 @x0 @x3))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(55,27-55,55)
           (= @x6 (FStar.Matrix.get_ij @x1 @x2 @x4 @x5)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(55,27-55,55)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 @x0)
              ;; def=FStar.Matrix.fsti(100,2-100,58); use=FStar.Matrix.fst(55,27-55,55)
              (= (FStar.Seq.Base.index uu___72 @x0 @x3 (FStar.Matrix.get_ij @x1 @x2 @x4 @x5)) @x7))
             ;; def=FStar.Matrix.fsti(100,7-100,56); use=FStar.Matrix.fst(55,27-55,55)
             (or
              label_3
              ;; def=FStar.Matrix.fsti(100,7-100,56); use=FStar.Matrix.fst(55,27-55,55)
              (=
               (FStar.Seq.Base.index uu___72 @x0 @x3 (FStar.Matrix.get_ij @x1 @x2 @x4 @x5))
               (FStar.Seq.Base.index
                uu___72
                @x0
                (FStar.Matrix.seq_of_matrix uu___72 @x0 @x1 @x2 @x3)
                (FStar.Matrix.get_ij @x1 @x2 @x4 @x5)))))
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

; QUERY ID: (FStar.Matrix.ijth, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___72 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (c: Type) (m: Prims.pos) (n: Prims.pos) (mx: FStar.Matrix.matrix c m n).
;   (m > 0 ==> m >= 0) /\
;   (forall (i: FStar.IntegerIntervals.under m).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let ijth’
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
       (HasType @x0 (Tm_type uu___72))
       (HasType @x1 Prims.pos)
       (HasType @x2 Prims.pos)
       (HasType @x3 (FStar.Matrix.matrix uu___72 @x0 @x1 @x2)))
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(55,27-55,55)
        (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(55,13-55,14)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(55,27-55,55)
         (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (FStar.IntegerIntervals.under @x1))
           ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(55,27-55,55)
           (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(55,16-55,17)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(55,27-55,55)
           (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.ijth, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___103 () Universe)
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
 (! ;; def=FStar.Matrix.fsti(104,2-104,69); use=FStar.Matrix.fsti(104,2-104,7)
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
; Encoding query formula : (forall (c: Type) (m: Prims.pos) (n: Prims.pos) (mx: FStar.Matrix.matrix c m n).
;     (m > 0 ==> m >= 0) /\
;     (forall (i: FStar.IntegerIntervals.under m).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (c: Type)
;     (m: Prims.pos)
;     (n: Prims.pos)
;     (mx: FStar.Matrix.matrix c m n)
;     (i: FStar.IntegerIntervals.under m)
;     (j: FStar.IntegerIntervals.under n)
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     FStar.IntegerIntervals.interval_condition 0 (m * n) (FStar.Matrix.get_ij m n i j) ==>
;     FStar.Matrix.get_ij m n i j >= 0 /\
;     FStar.Matrix.get_ij m n i j < FStar.Seq.Base.length (FStar.Matrix.seq_of_matrix mx))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Matrix.ijth_lemma’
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
   ;; def=FStar.Matrix.fsti(103,0-104,69); use=FStar.Matrix.fsti(103,0-104,69)
   (and
    ;; def=FStar.Matrix.fsti(103,0-104,69); use=FStar.Matrix.fsti(103,0-104,69)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___103))
        (HasType @x1 Prims.pos)
        (HasType @x2 Prims.pos)
        (HasType @x3 (FStar.Matrix.matrix uu___103 @x0 @x1 @x2)))
       ;; def=FStar.Matrix.fsti(103,0-104,69); use=FStar.Matrix.fsti(103,0-104,69)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(103,86-103,87)
         (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(103,86-103,87)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(103,86-103,87)
          (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Matrix.fsti(103,0-104,69); use=FStar.Matrix.fsti(103,0-104,69)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 (FStar.IntegerIntervals.under @x1))
            ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(103,102-103,103)
            (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(103,102-103,103)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(103,102-103,103)
            (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Matrix.fsti(103,0-104,69); use=FStar.Matrix.fsti(103,0-104,69)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___103))
        (HasType @x1 Prims.pos)
        (HasType @x2 Prims.pos)
        (HasType @x3 (FStar.Matrix.matrix uu___103 @x0 @x1 @x2))
        (HasType @x4 (FStar.IntegerIntervals.under @x1))
        (HasType @x5 (FStar.IntegerIntervals.under @x2))
        (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(104,52-104,68)
        (BoxBool_proj_0
         (FStar.IntegerIntervals.interval_condition
          (BoxInt 0)
          (Prims.op_Star @x1 @x2)
          (FStar.Matrix.get_ij @x1 @x2 @x4 @x5))))
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(104,52-104,68)
       (and
        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(104,52-104,68)
        (or
         label_3
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(104,52-104,68)
         (>= (BoxInt_proj_0 (FStar.Matrix.get_ij @x1 @x2 @x4 @x5)) (BoxInt_proj_0 (BoxInt 0))))
        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(104,52-104,68)
        (or
         label_4
         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(104,52-104,68)
         (<
          (BoxInt_proj_0 (FStar.Matrix.get_ij @x1 @x2 @x4 @x5))
          (BoxInt_proj_0
           (FStar.Seq.Base.length uu___103 @x0 (FStar.Matrix.seq_of_matrix uu___103 @x0 @x1 @x2 @x3)))))))
      :qid @query.2))))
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

; QUERY ID: (FStar.Matrix.ijth_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Matrix.ijth (Universe Term Term Term Term Term Term) Term)
(declare-fun
 Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db
 (Universe Term Term Term Term Term Term)
 Term)
; Equation for FStar.Matrix.ijth
;;; Fact-ids: Name FStar.Matrix.ijth; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(55,4-55,8); use=FStar.Matrix.fst(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Matrix.ijth @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (FStar.Seq.Base.index @u0 @x1 @x4 (FStar.Matrix.get_ij @x2 @x3 @x5 @x6)))
    :pattern ((FStar.Matrix.ijth @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_FStar.Matrix.ijth))
  :named equation_FStar.Matrix.ijth))
; haseq for Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db
;;; Fact-ids: Name FStar.Matrix.ijth; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(100,2-100,58); use=FStar.Matrix.fst(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u0 (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid
       (Prims.hasEq @u0 (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_7c067c17a9f6e5c93ba9f986b521b9db))
  :named haseqTm_refine_7c067c17a9f6e5c93ba9f986b521b9db))
; refinement_interpretation
;;; Fact-ids: Name FStar.Matrix.ijth; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(100,2-100,58); use=FStar.Matrix.fst(55,4-55,8)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.Matrix.fsti(100,7-100,56); use=FStar.Matrix.fst(55,4-55,8)
      (=
       @x1
       (FStar.Seq.Base.index
        @u2
        @x3
        (FStar.Matrix.seq_of_matrix @u2 @x3 @x4 @x5 @x6)
        (FStar.Matrix.get_ij @x4 @x5 @x7 @x8)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db))
  :named refinement_interpretation_Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db))
; refinement kinding
;;; Fact-ids: Name FStar.Matrix.ijth; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(100,2-100,58); use=FStar.Matrix.fst(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db))
  :named refinement_kinding_Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db))
; free var typing
;;; Fact-ids: Name FStar.Matrix.ijth; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(55,4-55,8); use=FStar.Matrix.fst(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.pos)
      (HasType @x3 Prims.pos)
      (HasType @x4 (FStar.Matrix.matrix @u0 @x1 @x2 @x3))
      (HasType @x5 (FStar.IntegerIntervals.under @x2))
      (HasType @x6 (FStar.IntegerIntervals.under @x3)))
     (HasType
      (FStar.Matrix.ijth @u0 @x1 @x2 @x3 @x4 @x5 @x6)
      (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
    :pattern ((FStar.Matrix.ijth @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Matrix.ijth))
  :named typing_FStar.Matrix.ijth))
(push) ;; push{1
; universe local constant
(declare-fun uu___103 () Universe)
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
 (! ;; def=FStar.Matrix.fst(58,3-58,70); use=FStar.Matrix.fst(58,73-58,75)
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
; Encoding query formula : forall (c: Type)
;   (m: Prims.pos)
;   (n: Prims.pos)
;   (mx: FStar.Matrix.matrix c m n)
;   (i: FStar.IntegerIntervals.under m)
;   (j: FStar.IntegerIntervals.under n).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       FStar.IntegerIntervals.interval_condition 0 (m * n) (FStar.Matrix.get_ij m n i j) ==>
;       FStar.Matrix.get_ij m n i j >= 0 /\
;       FStar.Matrix.get_ij m n i j < FStar.Seq.Base.length (FStar.Matrix.seq_of_matrix mx)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Matrix.ijth mx i j ==
;           FStar.Seq.Base.index (FStar.Matrix.seq_of_matrix mx) (FStar.Matrix.get_ij m n i j) ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ijth_lemma’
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
       (HasType @x0 (Tm_type uu___103))
       (HasType @x1 Prims.pos)
       (HasType @x2 Prims.pos)
       (HasType @x3 (FStar.Matrix.matrix uu___103 @x0 @x1 @x2))
       (HasType @x4 (FStar.IntegerIntervals.under @x1))
       (HasType @x5 (FStar.IntegerIntervals.under @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Matrix.fst(58,73-58,75); use=FStar.Matrix.fst(58,73-58,75)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(58,73-58,75)
           (BoxBool_proj_0
            (FStar.IntegerIntervals.interval_condition
             (BoxInt 0)
             (Prims.op_Star @x1 @x2)
             (FStar.Matrix.get_ij @x1 @x2 @x4 @x5))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(58,73-58,75)
          (and
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(58,53-58,69)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(58,73-58,75)
            (>= (BoxInt_proj_0 (FStar.Matrix.get_ij @x1 @x2 @x4 @x5)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(58,53-58,69)
           (or
            label_2
            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(58,73-58,75)
            (<
             (BoxInt_proj_0 (FStar.Matrix.get_ij @x1 @x2 @x4 @x5))
             (BoxInt_proj_0
              (FStar.Seq.Base.length
               uu___103
               @x0
               (FStar.Matrix.seq_of_matrix uu___103 @x0 @x1 @x2 @x3)))))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(58,73-58,75)
           (forall ((@x7 Term))
            (! (implies
              (and
               (or label_3 (HasType @x7 Prims.unit))
               ;; def=FStar.Matrix.fst(58,9-58,70); use=FStar.Matrix.fst(58,73-58,75)
               (or
                label_4
                ;; def=FStar.Matrix.fst(58,9-58,70); use=FStar.Matrix.fst(58,73-58,75)
                (=
                 (FStar.Matrix.ijth uu___103 @x0 @x1 @x2 @x3 @x4 @x5)
                 (FStar.Seq.Base.index
                  uu___103
                  @x0
                  (FStar.Matrix.seq_of_matrix uu___103 @x0 @x1 @x2 @x3)
                  (FStar.Matrix.get_ij @x1 @x2 @x4 @x5)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(58,73-58,75)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(58,73-58,75)
               (ApplyTT @x6 @x7)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(58,73-58,75)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(58,73-58,75)
                (ApplyTT @x6 @x7)))
             :qid @query.3)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x7 Term))
           (! (implies
             (HasType @x7 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x6 @x7)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Matrix.ijth_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___103 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (c: Type) (m: Prims.pos) (n: Prims.pos) (mx: FStar.Matrix.matrix c m n).
;   (m > 0 ==> m >= 0) /\
;   (forall (i: FStar.IntegerIntervals.under m).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let ijth_lemma’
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
       (HasType @x0 (Tm_type uu___103))
       (HasType @x1 Prims.pos)
       (HasType @x2 Prims.pos)
       (HasType @x3 (FStar.Matrix.matrix uu___103 @x0 @x1 @x2)))
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(58,73-58,75)
        (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(57,19-57,20)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(58,73-58,75)
         (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (FStar.IntegerIntervals.under @x1))
           ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(58,73-58,75)
           (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(57,22-57,23)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(58,73-58,75)
           (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.ijth_lemma, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Matrix.matrix_generator (Universe Term Term Term) Term)
; _: under m -> _: under n -> c
(declare-fun Tm_arrow_40916f69cbb43d885c4b9d96f6954d12 (Term Term Term Universe) Term)
; interpretation_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12
;;; Fact-ids: Name FStar.Matrix.matrix_generator; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(37,22-37,55); use=FStar.Matrix.fsti(37,37-37,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_40916f69cbb43d885c4b9d96f6954d12 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Matrix.fsti(37,22-37,55); use=FStar.Matrix.fsti(37,37-37,60)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.IntegerIntervals.under @x1))
          (HasType @x6 (FStar.IntegerIntervals.under @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) @x3))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Matrix_interpretation_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12.1))
      (IsTotFun @x0)
      ;; def=FStar.Matrix.fsti(37,22-37,55); use=FStar.Matrix.fsti(37,37-37,60)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 (FStar.IntegerIntervals.under @x1)) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Matrix_interpretation_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_40916f69cbb43d885c4b9d96f6954d12 @x1 @x2 @x3 @u4)))
    :qid FStar.Matrix_interpretation_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12))
  :named FStar.Matrix_interpretation_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12))
; Equation for FStar.Matrix.matrix_generator
;;; Fact-ids: Name FStar.Matrix.matrix_generator; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(37,5-37,21); use=FStar.Matrix.fsti(37,5-37,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Matrix.matrix_generator @u0 @x1 @x2 @x3)
     (Tm_arrow_40916f69cbb43d885c4b9d96f6954d12 @x2 @x3 @x1 @u0))
    :pattern ((FStar.Matrix.matrix_generator @u0 @x1 @x2 @x3))
    :qid equation_FStar.Matrix.matrix_generator))
  :named equation_FStar.Matrix.matrix_generator))
; kinding_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12
;;; Fact-ids: Name FStar.Matrix.matrix_generator; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(37,22-37,55); use=FStar.Matrix.fsti(37,37-37,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_40916f69cbb43d885c4b9d96f6954d12 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_40916f69cbb43d885c4b9d96f6954d12 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12))
  :named kinding_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12))
; free var typing
;;; Fact-ids: Name FStar.Matrix.matrix_generator; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(37,5-37,21); use=FStar.Matrix.fsti(37,5-37,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.pos) (HasType @x3 Prims.pos))
     (HasType (FStar.Matrix.matrix_generator @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :pattern ((FStar.Matrix.matrix_generator @u0 @x1 @x2 @x3))
    :qid typing_FStar.Matrix.matrix_generator))
  :named typing_FStar.Matrix.matrix_generator))
(push) ;; push{1
; universe local constant
(declare-fun uu___151 () Universe)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (c: Type)
;   (m: Prims.pos)
;   (n: Prims.pos)
;   (gen: FStar.Matrix.matrix_generator c m n)
;   (z: FStar.Matrix.matrix c m n).
;   (m > 0 ==> m >= 0) /\
;   (forall (any_result: Prims.pos).
;       m == any_result ==>
;       (forall (any_result: FStar.IntegerIntervals.interval_type 0 m).
;           FStar.IntegerIntervals.under m == any_result ==>
;           (forall (return_val: FStar.IntegerIntervals.interval_type 0 m).
;               return_val == FStar.IntegerIntervals.under m ==>
;               FStar.IntegerIntervals.under m == return_val ==>
;               (m > 0 ==> m >= 0) /\
;               (forall (i: FStar.IntegerIntervals.under m).
;                   (* - Could not prove post-condition *)
;                   (n > 0 ==> n >= 0) /\
;                   (forall (any_result: Prims.pos).
;                       n == any_result ==>
;                       (forall (any_result: FStar.IntegerIntervals.interval_type 0 n).
;                           FStar.IntegerIntervals.under n == any_result ==>
;                           (forall (return_val: FStar.IntegerIntervals.interval_type 0 n).
;                               return_val == FStar.IntegerIntervals.under n ==>
;                               FStar.IntegerIntervals.under n == return_val ==> n > 0 ==> n >= 0)))))
;       )) /\
;   ((forall (i: FStar.IntegerIntervals.under m) (j: FStar.IntegerIntervals.under n).
;         FStar.Matrix.ijth z i j == gen i j) ==>
;     m * n >= 0 /\
;     (forall (return_val: Prims.nat).
;         return_val == m * n ==>
;         (forall (any_result: FStar.IntegerIntervals.interval_type 0 (m * n)).
;             FStar.IntegerIntervals.under (m * n) == any_result ==>
;             (forall (return_val: FStar.IntegerIntervals.interval_type 0 (m * n)).
;                 return_val == FStar.IntegerIntervals.under (m * n) ==>
;                 FStar.IntegerIntervals.under (m * n) == return_val ==>
;                 m * n >= 0 /\
;                 (forall (ij: FStar.IntegerIntervals.under (m * n)).
;                     (* - Subtyping check failed\n  - Expected type i: Prims.nat{i < FStar.Seq.Base.length (seq_of_matrix z)}\n    got type FStar.IntegerIntervals.under (m * n) *)
;                     FStar.IntegerIntervals.interval_condition 0 (m * n) ij ==>
;                     ij >= 0 /\ ij < FStar.Seq.Base.length (FStar.Matrix.seq_of_matrix z))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let matrix_of’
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
       (HasType @x0 (Tm_type uu___151))
       (HasType @x1 Prims.pos)
       (HasType @x2 Prims.pos)
       (HasType @x3 (FStar.Matrix.matrix_generator uu___151 @x0 @x1 @x2))
       (HasType @x4 (FStar.Matrix.matrix uu___151 @x0 @x1 @x2)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(111,2-112,100)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(111,20-111,21)
        (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(111,20-111,21)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(111,20-111,21)
         (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(111,2-112,100)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.pos)
           ;; def=FStar.IntegerIntervals.fst(47,12-47,13); use=FStar.Matrix.fsti(111,2-112,100)
           (= @x1 @x5))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(111,2-112,100)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (FStar.IntegerIntervals.interval_type (BoxInt 0) @x1))
              ;; def=FStar.IntegerIntervals.fst(38,27-38,44); use=FStar.Matrix.fsti(111,14-111,21)
              (= (FStar.IntegerIntervals.under @x1) @x6))
             ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fsti(111,2-112,100)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (FStar.IntegerIntervals.interval_type (BoxInt 0) @x1))
                 ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fsti(111,2-112,100)
                 (= @x7 (FStar.IntegerIntervals.under @x1))
                 ;; def=Prims.fst(264,22-264,23); use=FStar.Matrix.fsti(111,2-112,100)
                 (= (FStar.IntegerIntervals.under @x1) @x7))
                ;; def=FStar.Matrix.fsti(111,2-112,100); use=FStar.Matrix.fsti(111,2-112,100)
                (and
                 (implies
                  ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(111,23-111,58)
                  (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(111,20-111,21)
                  (or
                   label_2
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(111,23-111,58)
                   (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                 ;; def=FStar.Matrix.fsti(111,2-112,100); use=FStar.Matrix.fsti(111,2-112,100)
                 (forall ((@x8 Term))
                  (! (implies
                    (HasType @x8 (FStar.IntegerIntervals.under @x1))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(111,23-111,58)
                    (and
                     (implies
                      ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(111,33-111,34)
                      (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(111,33-111,34)
                      (or
                       label_3
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(111,33-111,34)
                       (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(111,23-111,58)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 Prims.pos)
                         ;; def=FStar.IntegerIntervals.fst(47,12-47,13); use=FStar.Matrix.fsti(111,23-111,58)
                         (= @x2 @x9))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(111,23-111,58)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 (FStar.IntegerIntervals.interval_type (BoxInt 0) @x2))
                            ;; def=FStar.IntegerIntervals.fst(38,27-38,44); use=FStar.Matrix.fsti(111,27-111,34)
                            (= (FStar.IntegerIntervals.under @x2) @x10))
                           ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fsti(111,23-111,58)
                           (forall ((@x11 Term))
                            (! (implies
                              (and
                               (HasType @x11 (FStar.IntegerIntervals.interval_type (BoxInt 0) @x2))
                               ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fsti(111,23-111,58)
                               (= @x11 (FStar.IntegerIntervals.under @x2))
                               ;; def=Prims.fst(264,22-264,23); use=FStar.Matrix.fsti(111,23-111,58)
                               (= (FStar.IntegerIntervals.under @x2) @x11)
                               ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fsti(111,33-111,34)
                               (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                              ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(111,33-111,34)
                              (or
                               label_4
                               ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(111,33-111,34)
                               (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                             :qid @query.7)))
                          :qid @query.6)))
                       :qid @query.5))))
                   :qid @query.4))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       (implies
        ;; def=FStar.Matrix.fsti(111,2-111,59); use=FStar.Matrix.fsti(111,2-111,59)
        (forall ((@x5 Term) (@x6 Term))
         (! (implies
           (and
            (HasType @x5 (FStar.IntegerIntervals.under @x1))
            (HasType @x6 (FStar.IntegerIntervals.under @x2)))
           ;; def=FStar.Matrix.fsti(111,37-111,58); use=FStar.Matrix.fsti(111,37-111,58)
           (= (FStar.Matrix.ijth uu___151 @x0 @x1 @x2 @x4 @x5 @x6) (ApplyTT (ApplyTT @x3 @x5) @x6)))
          :qid @query.8))
        ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fsti(111,2-112,100)
        (and
         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(112,21-112,26)
         (or
          label_5
          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(112,21-112,26)
          (>= (BoxInt_proj_0 (Prims.op_Star @x1 @x2)) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fsti(111,2-112,100)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.nat)
             ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fsti(111,2-112,100)
             (= @x5 (Prims.op_Star @x1 @x2)))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fsti(111,2-112,100)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType
                 @x6
                 (FStar.IntegerIntervals.interval_type (BoxInt 0) (Prims.op_Star @x1 @x2)))
                ;; def=FStar.IntegerIntervals.fst(38,27-38,44); use=FStar.Matrix.fsti(112,15-112,26)
                (= (FStar.IntegerIntervals.under (Prims.op_Star @x1 @x2)) @x6))
               ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fsti(111,2-112,100)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType
                    @x7
                    (FStar.IntegerIntervals.interval_type (BoxInt 0) (Prims.op_Star @x1 @x2)))
                   ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fsti(111,2-112,100)
                   (= @x7 (FStar.IntegerIntervals.under (Prims.op_Star @x1 @x2)))
                   ;; def=Prims.fst(264,22-264,23); use=FStar.Matrix.fsti(111,2-112,100)
                   (= (FStar.IntegerIntervals.under (Prims.op_Star @x1 @x2)) @x7))
                  ;; def=FStar.Matrix.fsti(111,2-112,100); use=FStar.Matrix.fsti(111,2-112,100)
                  (and
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(112,21-112,26)
                   (or
                    label_6
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(112,21-112,26)
                    (>= (BoxInt_proj_0 (Prims.op_Star @x1 @x2)) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=FStar.Matrix.fsti(111,2-112,100); use=FStar.Matrix.fsti(111,2-112,100)
                   (forall ((@x8 Term))
                    (! (implies
                      (and
                       (HasType @x8 (FStar.IntegerIntervals.under (Prims.op_Star @x1 @x2)))
                       ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fsti(112,57-112,59)
                       (BoxBool_proj_0
                        (FStar.IntegerIntervals.interval_condition
                         (BoxInt 0)
                         (Prims.op_Star @x1 @x2)
                         @x8)))
                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(112,57-112,59)
                      (and
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(112,57-112,59)
                       (or
                        label_7
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fsti(112,57-112,59)
                        (>= (BoxInt_proj_0 @x8) (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(112,57-112,59)
                       (or
                        label_8
                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fsti(112,57-112,59)
                        (<
                         (BoxInt_proj_0 @x8)
                         (BoxInt_proj_0
                          (FStar.Seq.Base.length
                           uu___151
                           @x0
                           (FStar.Matrix.seq_of_matrix uu___151 @x0 @x1 @x2 @x4)))))))
                     :qid @query.12))))
                 :qid @query.11)))
              :qid @query.10)))
           :qid @query.9))))))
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

; QUERY ID: (FStar.Matrix.matrix_of, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun
 FStar.Algebra.CommMonoid.Equiv.CM
 (Universe Term Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@a (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@associativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@commutativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@congruence (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@eq (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@identity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@mult (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@unit (Term) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ (Universe Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@a (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@eq (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity (Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult (Universe Term Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok (Universe) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit (Universe Term Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq (Universe Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok (Universe) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.cm (Universe Term Term) Term)
; token
(declare-fun FStar.Algebra.CommMonoid.Equiv.cm@tok (Universe) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.equiv (Universe Term) Term)
; token
(declare-fun FStar.Algebra.CommMonoid.Equiv.equiv@tok (Universe) Term)
(declare-fun FStar.Matrix.foldm (Universe Term Term Term Term Term Term) Term)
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
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Permutation.foldm_snoc (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.foldr_snoc (Universe Universe Term Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.Seq.Properties.foldr_snoc.fuel_instrumented
 (Fuel Universe Universe Term Term Term Term Term)
 Term)
(declare-fun FStar.Seq.Properties.snoc (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.split (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.un_snoc (Universe Term Term) Term)
; _: 'a -> _: 'b -> 'b
(declare-fun Tm_arrow_074099188c180d8cce8e7f9a880a4b74 (Term Term Universe Universe) Term)
; projectee: cm a eq -> _: a -> _: a -> a
(declare-fun Tm_arrow_456e04671393f4983d978fcadc5ce3e4 (Universe) Term)
; x: a -> FStar.Pervasives.Lemma (ensures eq.eq (mult unit x) x)
(declare-fun Tm_arrow_6c5500042885b9cc1eced46408a1056f (Term Universe Term Term Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures eq x x)
(declare-fun Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 (Term Term Universe) Term)
; x: a -> y: a -> z: a -> w: a   -> FStar.Pervasives.Lemma (requires eq.eq x z /\ eq.eq y w) (ensures eq.eq (mult x y) (mult z w))
(declare-fun Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 (Universe Term Term Term) Term)
; x: a -> y: a -> z: a   -> FStar.Pervasives.Lemma (ensures eq.eq (mult (mult x y) z) (mult x (mult y z)))
(declare-fun Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 (Term Universe Term Term) Term)
; x: a -> y: a -> FStar.Pervasives.Lemma (requires eq x y) (ensures eq y x)
(declare-fun Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd (Term Term Universe) Term)
; x: a -> y: a -> z: a -> FStar.Pervasives.Lemma (requires eq x y /\ eq y z) (ensures eq x z)
(declare-fun Tm_arrow_c50dacffbddc8b7e8983e24975dde472 (Term Term Universe) Term)
; _: a -> _: a -> a
(declare-fun Tm_arrow_d64d4275ed8e577d65d5c1671754751b (Term Universe) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; x: a -> y: a -> FStar.Pervasives.Lemma (ensures eq.eq (mult x y) (mult y x))
(declare-fun Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf (Term Universe Term Term) Term)
; projectee: equiv a -> _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_fab84e6afc892ca93c78ca3949230b64 (Universe) Term)
(declare-fun Tm_refine_079809d6a4568acb4adbe11585a669ef (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_08c147be678c982b4c352f75d8eec630 (Term Term Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_5d9696350a157477e21b91be2606dfff (Universe Term) Term)
(declare-fun Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d (Universe Term Term) Term)
(declare-fun Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_9a97b1e6b8592dc7d674835070a48bbc (Universe Term Term Term) Term)
(declare-fun Tm_refine_b372a24d89856fd2323cc7a66e574377 (Universe Term Term) Term)
(declare-fun Tm_refine_b85d2a162d78f833de0a4223b666960d (Term Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun
 Tm_refine_d70b7477cee9e214d3da094d85921d96
 (Universe Term Term Term Term Term Term)
 Term)
(declare-fun
 Tm_refine_ed6514ea2e57229a44a63744c80130cd
 (Universe Term Term Term Term Term Term Term)
 Term)
; Discriminator definition
(define-fun is-FStar.Algebra.CommMonoid.Equiv.CM ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 189)
  (=
   __@x0
   (FStar.Algebra.CommMonoid.Equiv.CM
    (FStar.Algebra.CommMonoid.Equiv.CM_@0 __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@a __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@eq __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@unit __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@mult __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@identity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@associativity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@commutativity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@congruence __@x0)))))
; Discriminator definition
(define-fun is-FStar.Algebra.CommMonoid.Equiv.EQ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 119)
  (=
   __@x0
   (FStar.Algebra.CommMonoid.Equiv.EQ
    (FStar.Algebra.CommMonoid.Equiv.EQ_@0 __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@a __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@eq __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity __@x0)))))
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (FStar.Seq.Properties.foldr_snoc.fuel_instrumented MaxFuel @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :pattern ((FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid @fuel_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named @fuel_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (FStar.Seq.Properties.foldr_snoc.fuel_instrumented ZFuel @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :pattern
     ((FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid @fuel_irrelevance_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_0d8512a590581c5b0293a93bac1f5357))
  :named @kick_partial_app_0d8512a590581c5b0293a93bac1f5357))
; kick_partial_app
;;; Fact-ids: Name FStar.Seq.Permutation.func_sum; Namespace FStar.Seq.Permutation
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_de09ab49b083cf04933b4249bf4b94c7))
  :named @kick_partial_app_de09ab49b083cf04933b4249bf4b94c7))
; interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
          (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u1)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
; interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u2 @x3 @x4 @x5)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
; interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
; interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u1) @x2)
              @x3)
             @x5)
            @x7))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u1) @x2)
              @x3)
             @x6)
            @x8))
          (HasType @x5 @x2)
          (HasType @x6 @x2)
          (HasType @x7 @x2)
          (HasType @x8 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8)
          (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u1 @x2 @x3 @x5 @x7 @x6 @x8 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x2) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x2) (HasType @x6 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.3))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x2) (HasType @x6 @x2) (HasType @x7 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
; interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1) (HasType @x7 @x1))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)
          (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x1 @x3 @x4 @x5 @x6 @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
; interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          (HasType @x4 @x2)
          (HasType @x5 @x2))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_b85d2a162d78f833de0a4223b666960d @x1 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x2) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
; interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
           (ApplyTT (ApplyTT @x1 @x5) @x6))
          (HasType @x4 @x2)
          (HasType @x5 @x2)
          (HasType @x6 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_08c147be678c982b4c352f75d8eec630 @x1 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x2) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x2) (HasType @x5 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
; interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x5) @x6)
          (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
; interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u1)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
; interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
; Assumption: FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
        (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
         (! (implies
           (and
            (HasType @x3 @x1)
            (HasType @x4 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0))
            (HasType @x5 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u0 @x2 @x4 @x3))
            (HasType @x6 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u0 @x2 @x4))
            (HasType @x7 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u0 @x2 @x4))
            (HasType @x8 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x4)))
           (and
            (Valid (Prims.hasEq @u0 @x1))
            (Valid (Prims.hasEq @u0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u0 @x2 @x4 @x3)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u0 @x2 @x4)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u0 @x2 @x4)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x4)))))
          :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq.2)))
       (Valid (Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))))
      :pattern ((Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
      :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq.1))
    :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq))
  :named assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq))
; Assumption: FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
         (! (implies
           (and
            (HasType @x2 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
            (HasType @x3 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u0))
            (HasType @x4 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x2 @x1 @u0))
            (HasType @x5 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x2 @x1 @u0)))
           (and
            (Valid (Prims.hasEq @u0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x2 @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x2 @x1 @u0)))))
          :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq.2)))
       (Valid (Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
      :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq.1))
    :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq))
  :named assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     189
     (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.CM))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.CM))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 119 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.EQ))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 168 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.cm))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.cm))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.equiv))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.equiv))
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
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x10))
      (HasTypeFuel @u0 @x4 @x10)
      (HasTypeFuel @u0 @x5 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x10 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x10 @u1 @x11 @x5 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x10 @u1 @x11 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x10 @u1 @x11 @x5))
      (HasTypeFuel @u0 @x9 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x10 @x11 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11)))
    :qid data_elim_FStar.Algebra.CommMonoid.Equiv.CM))
  :named data_elim_FStar.Algebra.CommMonoid.Equiv.CM))
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x7 @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x7 @x3 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x3 @x7 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x3 @x7 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7)))
    :qid data_elim_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named data_elim_FStar.Algebra.CommMonoid.Equiv.EQ))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2)
      (HasTypeFuel @u0 @x5 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x2 @u1 @x3 @x5 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x2 @u1 @x3 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x2 @u1 @x3 @x5))
      (HasTypeFuel @u0 @x9 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x5)))
     (HasTypeFuel
      @u0
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
    :qid data_typing_intro_FStar.Algebra.CommMonoid.Equiv.CM@tok))
  :named data_typing_intro_FStar.Algebra.CommMonoid.Equiv.CM@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x2 @x3 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x3 @x2 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x3 @x2 @u1)))
     (HasTypeFuel
      @u0
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
    :qid data_typing_intro_FStar.Algebra.CommMonoid.Equiv.EQ@tok))
  :named data_typing_intro_FStar.Algebra.CommMonoid.Equiv.EQ@tok))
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
; Equation for FStar.Matrix.foldm
;;; Fact-ids: Name FStar.Matrix.foldm; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(62,4-62,9); use=FStar.Matrix.fst(62,4-62,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Matrix.foldm @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x5 @x6))
    :pattern ((FStar.Matrix.foldm @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_FStar.Matrix.foldm))
  :named equation_FStar.Matrix.foldm))
; Equation for FStar.Pervasives.Native.fst
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.fst))
  :named equation_FStar.Pervasives.Native.fst))
; Equation for FStar.Pervasives.Native.snd
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.snd))
  :named equation_FStar.Pervasives.Native.snd))
; Equation for FStar.Seq.Permutation.foldm_snoc
;;; Fact-ids: Name FStar.Seq.Permutation.foldm_snoc; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(72,4-72,14); use=FStar.Seq.Permutation.fsti(72,4-72,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4)
     (FStar.Seq.Properties.foldr_snoc
      @u0
      @u0
      @x1
      @x1
      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
      @x4
      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Seq.Permutation.foldm_snoc))
  :named equation_FStar.Seq.Permutation.foldm_snoc))
; Equation for FStar.Seq.Properties.snoc
;;; Fact-ids: Name FStar.Seq.Properties.snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(316,4-316,8); use=FStar.Seq.Properties.fsti(316,4-316,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3)
     (FStar.Seq.Base.append @u0 @x1 @x2 (FStar.Seq.Base.create @u0 @x1 (BoxInt 1) @x3)))
    :pattern ((FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Properties.snoc))
  :named equation_FStar.Seq.Properties.snoc))
; Equation for FStar.Seq.Properties.split
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,4-56,9); use=FStar.Seq.Properties.fsti(56,4-56,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Properties.split @u0 @x1 @x2 @x3)
     (FStar.Pervasives.Native.Mktuple2
      @u0
      @u0
      (FStar.Seq.Base.seq @u0 @x1)
      (FStar.Seq.Base.seq @u0 @x1)
      (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) @x3)
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 (FStar.Seq.Base.length @u0 @x1 @x2))))
    :pattern ((FStar.Seq.Properties.split @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Properties.split))
  :named equation_FStar.Seq.Properties.split))
; Equation for FStar.Seq.Properties.un_snoc
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,4-365,11); use=FStar.Seq.Properties.fsti(365,4-365,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Properties.un_snoc @u0 @x1 @x2)
     (let
       ((@lb3
         (FStar.Seq.Properties.split
          @u0
          @x1
          @x2
          (Prims.op_Subtraction (FStar.Seq.Base.length @u0 @x1 @x2) (BoxInt 1)))))
      (FStar.Pervasives.Native.Mktuple2
       @u0
       @u0
       (FStar.Seq.Base.seq @u0 @x1)
       @x1
       (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)
       (FStar.Seq.Base.index @u0 @x1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb3) (BoxInt 0)))))
    :pattern ((FStar.Seq.Properties.un_snoc @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.un_snoc))
  :named equation_FStar.Seq.Properties.un_snoc))
; Equation for fuel-instrumented recursive function: FStar.Seq.Properties.foldr_snoc
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x4 @x3 @u2 @u1))
      (HasType @x6 (FStar.Seq.Base.seq @u2 @x4))
      (HasType @x7 @x3))
     (=
      (FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (let ((@lb8 (Prims.op_Equality Prims.int (FStar.Seq.Base.length @u2 @x4 @x6) (BoxInt 0))))
       (ite
        (= @lb8 (BoxBool true))
        @x7
        (let ((@lb9 (FStar.Seq.Properties.un_snoc @u2 @x4 @x6)))
         (ApplyTT
          (ApplyTT @x5 (FStar.Pervasives.Native.Mktuple2_@_2 @lb9))
          (FStar.Seq.Properties.foldr_snoc.fuel_instrumented
           @u0
           @u1
           @u2
           @x3
           @x4
           @x5
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb9)
           @x7)))))))
    :weight 0
    :pattern
     ((FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_with_fuel_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named equation_with_fuel_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; fresh token
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (= 169 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
    :qid fresh_token_FStar.Algebra.CommMonoid.Equiv.cm@tok))
  :named fresh_token_FStar.Algebra.CommMonoid.Equiv.cm@tok))
; fresh token
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
    :qid fresh_token_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
  :named fresh_token_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.cm @u2 @x3 @x4))
     (and
      (is-FStar.Algebra.CommMonoid.Equiv.CM @x1)
      (= @u2 (FStar.Algebra.CommMonoid.Equiv.CM_@0 @x1))
      (= @x3 (FStar.Algebra.CommMonoid.Equiv.CM_@a @x1))
      (= @x4 (FStar.Algebra.CommMonoid.Equiv.CM_@eq @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.cm @u2 @x3 @x4)))
    :qid fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.cm))
  :named fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.cm))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.equiv @u2 @x3))
     (and
      (is-FStar.Algebra.CommMonoid.Equiv.EQ @x1)
      (= @u2 (FStar.Algebra.CommMonoid.Equiv.EQ_@0 @x1))
      (= @x3 (FStar.Algebra.CommMonoid.Equiv.EQ_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.equiv @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.equiv))
  :named fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.equiv))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0)
     (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0))
    :qid function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
; function token typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0)
     (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0))
    :qid function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
; haseq for Tm_refine_079809d6a4568acb4adbe11585a669ef
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_079809d6a4568acb4adbe11585a669ef))
  :named haseqTm_refine_079809d6a4568acb4adbe11585a669ef))
; haseq for Tm_refine_08c147be678c982b4c352f75d8eec630
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_08c147be678c982b4c352f75d8eec630))
  :named haseqTm_refine_08c147be678c982b4c352f75d8eec630))
; haseq for Tm_refine_0ce91af3d6762ea7d913b870f9e33a01
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1))))
    :qid haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; haseq for Tm_refine_1628fa8159c35bdaa68f121a383a6a00
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2))))
    :qid haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
; haseq for Tm_refine_1ba8fd8bb363097813064c67740b2de5
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2))))
    :qid haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
; haseq for Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1))))
    :qid haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; haseq for Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1))))
    :qid haseqTm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named haseqTm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
; haseq for Tm_refine_444061fd0bd0053c4f27fa233082c9ca
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
; haseq for Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; haseq for Tm_refine_5d9696350a157477e21b91be2606dfff
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Properties.fsti(365,22-365,46)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1))))
    :qid haseqTm_refine_5d9696350a157477e21b91be2606dfff))
  :named haseqTm_refine_5d9696350a157477e21b91be2606dfff))
; haseq for Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2))))
    :qid haseqTm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named haseqTm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; haseq for Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named haseqTm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
; haseq for Tm_refine_9a97b1e6b8592dc7d674835070a48bbc
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(585,2-585,36); use=FStar.Seq.Properties.fsti(585,2-585,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9a97b1e6b8592dc7d674835070a48bbc))
  :named haseqTm_refine_9a97b1e6b8592dc7d674835070a48bbc))
; haseq for Tm_refine_b372a24d89856fd2323cc7a66e574377
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Properties.fsti(365,53-365,95)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2 @u0 @u0 (FStar.Seq.Base.seq @u0 @x2) @x2))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2))))
    :qid haseqTm_refine_b372a24d89856fd2323cc7a66e574377))
  :named haseqTm_refine_b372a24d89856fd2323cc7a66e574377))
; haseq for Tm_refine_b85d2a162d78f833de0a4223b666960d
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2))))
    :qid haseqTm_refine_b85d2a162d78f833de0a4223b666960d))
  :named haseqTm_refine_b85d2a162d78f833de0a4223b666960d))
; haseq for Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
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
; haseq for Tm_refine_d70b7477cee9e214d3da094d85921d96
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_d70b7477cee9e214d3da094d85921d96))
  :named haseqTm_refine_d70b7477cee9e214d3da094d85921d96))
; haseq for Tm_refine_ed6514ea2e57229a44a63744c80130cd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named haseqTm_refine_ed6514ea2e57229a44a63744c80130cd))
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (and
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok.1))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
      (HasType (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2) (Tm_type @u0)))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok.2)))
  :named kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok))
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (and
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok.1)))
  :named kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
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
; kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
  :named kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
; kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
  :named kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
; kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
  :named kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
; kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
  :named kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
; kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
  :named kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
; kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
  :named kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
; kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
  :named kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
; kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
  :named kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
; kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
  :named kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
; kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
  :named kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
; Lemma: FStar.Seq.Base.lemma_create_len
;;; Fact-ids: Name FStar.Seq.Base.lemma_create_len; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 @x1))
     ;; def=FStar.Seq.Base.fsti(94,11-94,36); use=FStar.Seq.Base.fsti(94,11-94,36)
     (= (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3)) @x2))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_create_len))
  :named lemma_FStar.Seq.Base.lemma_create_len))
; Lemma: FStar.Seq.Base.lemma_index_app1
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app1; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(150,11-150,49); use=FStar.Seq.Base.fsti(150,11-150,49)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index @u0 @x1 @x2 @x4)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app1))
  :named lemma_FStar.Seq.Base.lemma_index_app1))
; Lemma: FStar.Seq.Base.lemma_index_app2
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     ;; def=FStar.Seq.Base.fsti(155,11-155,63); use=FStar.Seq.Base.fsti(155,11-155,63)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index
       @u0
       @x1
       @x3
       (Prims.op_Subtraction @x4 (FStar.Seq.Base.length @u0 @x1 @x2)))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app2))
  :named lemma_FStar.Seq.Base.lemma_index_app2))
; Lemma: FStar.Seq.Base.lemma_index_create
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_create; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
     ;; def=FStar.Seq.Base.fsti(135,11-135,38); use=FStar.Seq.Base.fsti(135,11-135,38)
     (= (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3) @x4) @x3))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_create))
  :named lemma_FStar.Seq.Base.lemma_index_create))
; Lemma: FStar.Seq.Base.lemma_index_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x4 @x3)))
     ;; def=FStar.Seq.Base.fsti(160,11-160,53); use=FStar.Seq.Base.fsti(160,11-160,53)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5)
      (FStar.Seq.Base.index @u0 @x1 @x2 (Prims.op_Addition @x5 @x3))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5))
    :qid lemma_FStar.Seq.Base.lemma_index_slice))
  :named lemma_FStar.Seq.Base.lemma_index_slice))
; Lemma: FStar.Seq.Base.lemma_len_append
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_append; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(124,11-124,58); use=FStar.Seq.Base.fsti(124,11-124,58)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3))
      (Prims.op_Addition (FStar.Seq.Base.length @u0 @x1 @x2) (FStar.Seq.Base.length @u0 @x1 @x3))))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_len_append))
  :named lemma_FStar.Seq.Base.lemma_len_append))
; Lemma: FStar.Seq.Base.lemma_len_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(129,11-129,41); use=FStar.Seq.Base.fsti(129,11-129,41)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
      (Prims.op_Subtraction @x4 @x3)))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_FStar.Seq.Base.lemma_len_slice))
  :named lemma_FStar.Seq.Base.lemma_len_slice))
; Lemma: FStar.Seq.Properties.slice_is_empty
;;; Fact-ids: Name FStar.Seq.Properties.slice_is_empty; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(608,11-608,37); use=FStar.Seq.Properties.fsti(608,11-608,37)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3) (FStar.Seq.Base.empty @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3))
    :qid lemma_FStar.Seq.Properties.slice_is_empty))
  :named lemma_FStar.Seq.Properties.slice_is_empty))
; Lemma: FStar.Seq.Properties.slice_length
;;; Fact-ids: Name FStar.Seq.Properties.slice_length; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(616,11-616,38); use=FStar.Seq.Properties.fsti(616,11-616,38)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Properties.slice_length))
  :named lemma_FStar.Seq.Properties.slice_length))
; Lemma: FStar.Seq.Properties.slice_slice
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 Prims.nat)
      (HasType @x6 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x5 @x4 @x3)))
     ;; def=FStar.Seq.Properties.fsti(628,11-628,71); use=FStar.Seq.Properties.fsti(628,11-628,71)
     (=
      (FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6)
      (FStar.Seq.Base.slice @u0 @x1 @x2 (Prims.op_Addition @x3 @x5) (Prims.op_Addition @x3 @x6))))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6))
    :qid lemma_FStar.Seq.Properties.slice_slice))
  :named lemma_FStar.Seq.Properties.slice_slice))
; Lemma: FStar.Seq.Properties.snoc_slice_index
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(588,11-588,64); use=FStar.Seq.Properties.fsti(588,11-588,64)
     (=
      (FStar.Seq.Properties.snoc
       @u0
       @x1
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)
       (FStar.Seq.Base.index @u0 @x1 @x2 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 (Prims.op_Addition @x4 (BoxInt 1)))))
    :pattern
     ((FStar.Seq.Properties.snoc
       @u0
       @x1
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)
       (FStar.Seq.Base.index @u0 @x1 @x2 @x4)))
    :qid lemma_FStar.Seq.Properties.snoc_slice_index))
  :named lemma_FStar.Seq.Properties.snoc_slice_index))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (FStar.Algebra.CommMonoid.Equiv.CM_@mult @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8); use=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3)
     (FStar.Algebra.CommMonoid.Equiv.CM_@unit @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (FStar.Algebra.CommMonoid.Equiv.EQ_@eq @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_1 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_2 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@0
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@0))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@a
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x1)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@a))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@associativity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@associativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@associativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@commutativity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@commutativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@commutativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@congruence
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@congruence))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@congruence))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@eq
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x2)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@eq))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@identity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@identity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@identity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@mult
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@unit
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@0
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @u0)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@0))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@a
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x1)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@a))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@eq
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x2)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x3)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x4)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 @x6) @x7))
             @x7)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef))
  :named refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_08c147be678c982b4c352f75d8eec630 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
         (ApplyTT (ApplyTT @x2 @x3) @x4))
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
         (ApplyTT (ApplyTT @x2 @x4) @x5))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
             (ApplyTT (ApplyTT @x2 @x3) @x5)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
            (= @x6 @x1)))
          :qid refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_08c147be678c982b4c352f75d8eec630 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630))
  :named refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Base.fsti(46,37-46,47); use=FStar.Seq.Base.fsti(46,37-46,47)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (BoxInt 0))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(382,68-382,87); use=FStar.Seq.Properties.fsti(382,68-382,87)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(625,12-625,20); use=FStar.Seq.Properties.fsti(625,12-625,20)
      (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(625,24-625,37); use=FStar.Seq.Properties.fsti(625,24-625,37)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,94-158,103); use=FStar.Seq.Base.fsti(158,94-158,103)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
            (ApplyTT (ApplyTT @x2 @x3) @x3)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(153,63-153,88); use=FStar.Seq.Base.fsti(153,63-153,88)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (Prims.op_Addition (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))))
      ;; def=FStar.Seq.Base.fsti(153,92-153,106); use=FStar.Seq.Base.fsti(153,92-153,106)
      (<= (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Properties.fsti(365,22-365,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5d9696350a157477e21b91be2606dfff @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Properties.fsti(365,31-365,44)
      (not (= (FStar.Seq.Base.length @u2 @x3 @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5d9696350a157477e21b91be2606dfff @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_5d9696350a157477e21b91be2606dfff))
  :named refinement_interpretation_Tm_refine_5d9696350a157477e21b91be2606dfff))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(56,38-56,44); use=FStar.Seq.Properties.fsti(56,38-56,44)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(56,48-56,61); use=FStar.Seq.Properties.fsti(56,48-56,61)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named refinement_interpretation_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 @x6) @x7))
             (ApplyTT (ApplyTT @x5 @x7) @x6))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(585,2-585,36); use=FStar.Seq.Properties.fsti(585,2-585,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(585,11-585,17); use=FStar.Seq.Properties.fsti(585,11-585,17)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(585,21-585,33); use=FStar.Seq.Properties.fsti(585,21-585,33)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
  :named refinement_interpretation_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Properties.fsti(365,53-365,95)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u2 (FStar.Seq.Base.seq @u2 @x4) @x4))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Properties.fsti(365,68-365,93)
      (=
       @x3
       (FStar.Seq.Properties.snoc
        @u2
        @x4
        (FStar.Pervasives.Native.fst @u2 @u2 (FStar.Seq.Base.seq @u2 @x4) @x4 @x1)
        (FStar.Pervasives.Native.snd @u2 @u2 (FStar.Seq.Base.seq @u2 @x4) @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b372a24d89856fd2323cc7a66e574377))
  :named refinement_interpretation_Tm_refine_b372a24d89856fd2323cc7a66e574377))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b85d2a162d78f833de0a4223b666960d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
         (ApplyTT (ApplyTT @x2 @x3) @x4))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
             (ApplyTT (ApplyTT @x2 @x4) @x3)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
            (= @x5 @x1)))
          :qid refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b85d2a162d78f833de0a4223b666960d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d))
  :named refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,60-158,66); use=FStar.Seq.Base.fsti(158,60-158,66)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Base.fsti(158,70-158,83); use=FStar.Seq.Base.fsti(158,70-158,83)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
       (forall ((@x9 Term))
        (! (implies
          (and
           (HasType @x9 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 (ApplyTT (ApplyTT @x5 @x6) @x7)) @x8))
             (ApplyTT (ApplyTT @x5 @x6) (ApplyTT (ApplyTT @x5 @x7) @x8)))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
           (= @x9 @x1)))
         :qid refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96))
  :named refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
           @x5)
          @x6))
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
           @x7)
          @x8))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (forall ((@x10 Term))
         (! (implies
           (and
            (HasType @x10 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
                @x4)
               (ApplyTT (ApplyTT @x9 @x5) @x7))
              (ApplyTT (ApplyTT @x9 @x6) @x8))))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
            (= @x10 @x1)))
          :qid refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd.1))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_079809d6a4568acb4adbe11585a669ef))
  :named refinement_kinding_Tm_refine_079809d6a4568acb4adbe11585a669ef))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_08c147be678c982b4c352f75d8eec630))
  :named refinement_kinding_Tm_refine_08c147be678c982b4c352f75d8eec630))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named refinement_kinding_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Properties.fsti(365,22-365,46)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_5d9696350a157477e21b91be2606dfff))
  :named refinement_kinding_Tm_refine_5d9696350a157477e21b91be2606dfff))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named refinement_kinding_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named refinement_kinding_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(585,2-585,36); use=FStar.Seq.Properties.fsti(585,2-585,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
  :named refinement_kinding_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Properties.fsti(365,53-365,95)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2) (Tm_type (U_max @u0 @u0)))
    :pattern
     ((HasType (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_b372a24d89856fd2323cc7a66e574377))
  :named refinement_kinding_Tm_refine_b372a24d89856fd2323cc7a66e574377))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b85d2a162d78f833de0a4223b666960d))
  :named refinement_kinding_Tm_refine_b85d2a162d78f833de0a4223b666960d))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d70b7477cee9e214d3da094d85921d96))
  :named refinement_kinding_Tm_refine_d70b7477cee9e214d3da094d85921d96))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named refinement_kinding_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
; subterm ordering
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11)))
    :qid subterm_ordering_FStar.Algebra.CommMonoid.Equiv.CM))
  :named subterm_ordering_FStar.Algebra.CommMonoid.Equiv.CM))
; subterm ordering
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7)))
    :qid subterm_ordering_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named subterm_ordering_FStar.Algebra.CommMonoid.Equiv.EQ))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
        @x3)
       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
         @x3))
      :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult.1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
; Name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2)
       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
      :pattern
       ((ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
      :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
      :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq.1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1) @x2)
     (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.cm@tok))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.cm@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0) @x1)
     (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :pattern ((ApplyTT (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0) @x1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x4 @x3 @u2 @u1))
      (HasType @x6 (FStar.Seq.Base.seq @u2 @x4))
      (HasType @x7 @x3))
     (HasType
      (FStar.Seq.Properties.foldr_snoc.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      @x3))
    :pattern ((FStar.Seq.Properties.foldr_snoc.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid token_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named token_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
     (HasType
      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
      (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8); use=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
     (HasType (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
     (HasType
      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
      (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
; free var typing
;;; Fact-ids: Name FStar.Matrix.foldm; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(62,4-62,9); use=FStar.Matrix.fst(62,4-62,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 Prims.pos)
      (HasType @x4 Prims.pos)
      (HasType @x5 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
      (HasType @x6 (FStar.Matrix.matrix @u0 @x1 @x3 @x4)))
     (HasType (FStar.Matrix.foldm @u0 @x1 @x2 @x3 @x4 @x5 @x6) @x1))
    :pattern ((FStar.Matrix.foldm @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Matrix.foldm))
  :named typing_FStar.Matrix.foldm))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.fst))
  :named typing_FStar.Pervasives.Native.fst))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.snd))
  :named typing_FStar.Pervasives.Native.snd))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.append; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(58,4-58,10); use=FStar.Seq.Base.fsti(58,4-58,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.append @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.append))
  :named typing_FStar.Seq.Base.append))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.create; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(34,4-34,10); use=FStar.Seq.Base.fsti(34,4-34,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 @x1))
     (HasType (FStar.Seq.Base.create @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.create @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.create))
  :named typing_FStar.Seq.Base.create))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,4-46,9); use=FStar.Seq.Base.fsti(46,4-46,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Seq.Base.empty @u0 @x1) (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
    :pattern ((FStar.Seq.Base.empty @u0 @x1))
    :qid typing_FStar.Seq.Base.empty))
  :named typing_FStar.Seq.Base.empty))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,4-64,9); use=FStar.Seq.Base.fsti(64,4-64,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     (HasType (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Base.slice))
  :named typing_FStar.Seq.Base.slice))
; free var typing
;;; Fact-ids: Name FStar.Seq.Permutation.foldm_snoc; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(72,4-72,14); use=FStar.Seq.Permutation.fsti(72,4-72,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Permutation.foldm_snoc))
  :named typing_FStar.Seq.Permutation.foldm_snoc))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x3 @x2 @u1 @u0))
      (HasType @x5 (FStar.Seq.Base.seq @u1 @x3))
      (HasType @x6 @x2))
     (HasType (FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6) @x2))
    :pattern ((FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Seq.Properties.foldr_snoc))
  :named typing_FStar.Seq.Properties.foldr_snoc))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(316,4-316,8); use=FStar.Seq.Properties.fsti(316,4-316,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)) (HasType @x3 @x1))
     (HasType (FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Properties.snoc))
  :named typing_FStar.Seq.Properties.snoc))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,4-56,9); use=FStar.Seq.Properties.fsti(56,4-56,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2)))
     (HasType
      (FStar.Seq.Properties.split @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2
       @u0
       @u0
       (FStar.Seq.Base.seq @u0 @x1)
       (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((FStar.Seq.Properties.split @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Properties.split))
  :named typing_FStar.Seq.Properties.split))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,4-365,11); use=FStar.Seq.Properties.fsti(365,4-365,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1)))
     (HasType
      (FStar.Seq.Properties.un_snoc @u0 @x1 @x2)
      (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x2 @x1)))
    :pattern ((FStar.Seq.Properties.un_snoc @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.un_snoc))
  :named typing_FStar.Seq.Properties.un_snoc))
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
; universe local constant
(declare-fun uu___116 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_de6d9d40e9e7d960039594a93361e36b))
  :named @kick_partial_app_de6d9d40e9e7d960039594a93361e36b))

; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (m: Prims.pos)
;   (n: Prims.pos)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq)
;   (mx: FStar.Matrix.matrix c m n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         eq.eq (FStar.Matrix.foldm cm mx)
;           (FStar.Seq.Permutation.foldm_snoc cm (FStar.Matrix.seq_of_matrix mx)) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         eq.eq (FStar.Matrix.foldm cm mx) (FStar.Matrix.foldm cm mx) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let matrix_fold_equals_fold_of_seq’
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
       (HasType @x0 (Tm_type uu___116))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___116 @x0))
       (HasType @x2 Prims.pos)
       (HasType @x3 Prims.pos)
       (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm uu___116 @x0 @x1))
       (HasType @x5 (FStar.Matrix.matrix uu___116 @x0 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(66,4-66,32)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.Matrix.fst(65,19-65,74); use=FStar.Matrix.fst(66,4-66,32)
              (or
               label_2
               ;; def=FStar.Matrix.fst(65,19-65,74); use=FStar.Matrix.fst(66,4-66,32)
               (Valid
                ;; def=FStar.Matrix.fst(65,19-65,74); use=FStar.Matrix.fst(66,4-66,32)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___116) @x0)
                   @x1)
                  (FStar.Matrix.foldm uu___116 @x0 @x1 @x2 @x3 @x4 @x5))
                 (FStar.Seq.Permutation.foldm_snoc
                  uu___116
                  @x0
                  @x1
                  @x4
                  (FStar.Matrix.seq_of_matrix uu___116 @x0 @x2 @x3 @x5))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(66,4-66,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(66,4-66,32)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(66,4-66,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(66,4-66,32)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(66,4-66,32)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 Prims.unit)
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Matrix.fst(66,7-66,18)
             (Valid
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Matrix.fst(66,7-66,18)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___116) @x0)
                 @x1)
                (FStar.Matrix.foldm uu___116 @x0 @x1 @x2 @x3 @x4 @x5))
               (FStar.Matrix.foldm uu___116 @x0 @x1 @x2 @x3 @x4 @x5))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(66,4-66,32)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(66,4-66,32)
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

; QUERY ID: (FStar.Matrix.matrix_fold_equals_fold_of_seq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; kick_partial_app
;;; Fact-ids: Name FStar.Matrix.matrix_fold_equals_fold_of_seq; Namespace FStar.Matrix
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_8e35ce0efd35a16db1cbb5fa4dec9031))
  :named @kick_partial_app_8e35ce0efd35a16db1cbb5fa4dec9031))
; Lemma: FStar.Matrix.matrix_fold_equals_fold_of_seq
;;; Fact-ids: Name FStar.Matrix.matrix_fold_equals_fold_of_seq; Namespace FStar.Matrix
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 Prims.pos)
      (HasType @x4 Prims.pos)
      (HasType @x5 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
      (HasType @x6 (FStar.Matrix.matrix @u0 @x1 @x3 @x4)))
     ;; def=FStar.Matrix.fsti(121,20-121,75); use=FStar.Matrix.fst(64,4-64,34)
     (Valid
      ;; def=FStar.Matrix.fsti(121,20-121,75); use=FStar.Matrix.fst(64,4-64,34)
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2)
        (FStar.Matrix.foldm @u0 @x1 @x2 @x3 @x4 @x5 @x6))
       (FStar.Seq.Permutation.foldm_snoc
        @u0
        @x1
        @x2
        @x5
        (FStar.Matrix.seq_of_matrix @u0 @x1 @x3 @x4 @x6)))))
    :pattern ((FStar.Matrix.foldm @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid lemma_FStar.Matrix.matrix_fold_equals_fold_of_seq))
  :named lemma_FStar.Matrix.matrix_fold_equals_fold_of_seq))
(push) ;; push{1
; universe local constant
(declare-fun uu___84 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (m: Prims.pos)
;   (n: Prims.pos)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq)
;   (mx: FStar.Matrix.matrix c m n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Matrix.foldm cm mx == FStar.Seq.Permutation.foldm_snoc cm mx ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let matrix_fold_internal’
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
       (HasType @x0 (Tm_type uu___84))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___84 @x0))
       (HasType @x2 Prims.pos)
       (HasType @x3 Prims.pos)
       (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm uu___84 @x0 @x1))
       (HasType @x5 (FStar.Matrix.matrix uu___84 @x0 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(69,57-69,59)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.Matrix.fst(69,19-69,53); use=FStar.Matrix.fst(69,57-69,59)
              (or
               label_2
               ;; def=FStar.Matrix.fst(69,19-69,53); use=FStar.Matrix.fst(69,57-69,59)
               (=
                (FStar.Matrix.foldm uu___84 @x0 @x1 @x2 @x3 @x4 @x5)
                (FStar.Seq.Permutation.foldm_snoc uu___84 @x0 @x1 @x4 @x5))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(69,57-69,59)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(69,57-69,59)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(69,57-69,59)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(69,57-69,59)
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

; QUERY ID: (FStar.Matrix.matrix_fold_internal, 1)
; STATUS: unsat
