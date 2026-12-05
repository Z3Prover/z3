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

(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (= (Prims.pow2 @x0) (Prims.pow2.fuel_instrumented MaxFuel @x0))
    :pattern ((Prims.pow2 @x0))
    :qid @fuel_correspondence_Prims.pow2.fuel_instrumented))
  :named @fuel_correspondence_Prims.pow2.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (= (Prims.pow2.fuel_instrumented (SFuel @u0) @x1) (Prims.pow2.fuel_instrumented ZFuel @x1))
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Prims.pow2.fuel_instrumented))
  :named @fuel_irrelevance_Prims.pow2.fuel_instrumented))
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
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; Equation for fuel-instrumented recursive function: Prims.pow2
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.nat)
     (=
      (Prims.pow2.fuel_instrumented (SFuel @u0) @x1)
      (let ((@lb2 @x1))
       (ite
        (= @lb2 (BoxInt 0))
        (BoxInt 1)
        (Prims.op_Star
         (BoxInt 2)
         (Prims.pow2.fuel_instrumented @u0 (Prims.op_Subtraction @x1 (BoxInt 1))))))))
    :weight 0
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid equation_with_fuel_Prims.pow2.fuel_instrumented))
  :named equation_with_fuel_Prims.pow2.fuel_instrumented))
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
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
; Typing correspondence of token to term
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
; free var typing
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (Prims.pow2 @x0) Prims.pos))
    :pattern ((Prims.pow2 @x0))
    :qid typing_Prims.pow2))
  :named typing_Prims.pow2))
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
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (match x with
;           | 0 -> Prims.pow2 x = 1
;           | 1 -> Prims.pow2 x = 2
;           | 8 -> Prims.pow2 x = 256
;           | 16 -> Prims.pow2 x = 65536
;           | 31 -> Prims.pow2 x = 2147483648
;           | 32 -> Prims.pow2 x = 4294967296
;           | 63 -> Prims.pow2 x = 9223372036854775808
;           | 64 -> Prims.pow2 x = 18446744073709551616
;           | _ -> Prims.l_True) ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (x == 0 ==> (forall (pure_result: Prims.unit). Prims.pow2 0 == 1 ==> k pure_result)) /\
;         (~(x = 0) ==>
;           (x == 1 ==> (forall (pure_result: Prims.unit). Prims.pow2 1 == 2 ==> k pure_result)) /\
;           (~(x = 1) ==>
;             (x == 8 ==> (forall (pure_result: Prims.unit). Prims.pow2 8 == 256 ==> k pure_result)) /\
;             (~(x = 8) ==>
;               (x == 16 ==>
;                 (forall (pure_result: Prims.unit). Prims.pow2 16 == 65536 ==> k pure_result)) /\
;               (~(x = 16) ==>
;                 (x == 31 ==>
;                   (forall (pure_result: Prims.unit). Prims.pow2 31 == 2147483648 ==> k pure_result)) /\
;                 (~(x = 31) ==>
;                   (x == 32 ==>
;                     (forall (pure_result: Prims.unit). Prims.pow2 32 == 4294967296 ==> k pure_result
;                     )) /\
;                   (~(x = 32) ==>
;                     (x == 63 ==>
;                       (forall (pure_result: Prims.unit).
;                           Prims.pow2 63 == 9223372036854775808 ==> k pure_result)) /\
;                     (~(x = 63) ==>
;                       (x == 64 ==>
;                         (forall (pure_result: Prims.unit).
;                             Prims.pow2 64 == 18446744073709551616 ==> k pure_result)) /\
;                       (~(x = 64) ==>
;                         (forall (b: Prims.int).
;                             x == b ==> (forall (any_result: Prims.unit). k any_result)))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pow2_values’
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
      (HasType @x0 Prims.nat)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fst(25,3-34,13)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              (let ((@lb3 @x0))
               (ite
                (= @lb3 (BoxInt 0))
                ;; def=FStar.Int.fsti(27,11-27,14); use=FStar.Int.fst(25,3-34,13)
                (or
                 label_2
                 ;; def=FStar.Int.fsti(27,11-27,14); use=FStar.Int.fst(25,3-34,13)
                 (= (Prims.pow2 @x0) (BoxInt 1)))
                (ite
                 (= @lb3 (BoxInt 1))
                 ;; def=FStar.Int.fsti(28,11-28,14); use=FStar.Int.fst(25,3-34,13)
                 (or
                  label_3
                  ;; def=FStar.Int.fsti(28,11-28,14); use=FStar.Int.fst(25,3-34,13)
                  (= (Prims.pow2 @x0) (BoxInt 2)))
                 (ite
                  (= @lb3 (BoxInt 8))
                  ;; def=FStar.Int.fsti(29,11-29,16); use=FStar.Int.fst(25,3-34,13)
                  (or
                   label_4
                   ;; def=FStar.Int.fsti(29,11-29,16); use=FStar.Int.fst(25,3-34,13)
                   (= (Prims.pow2 @x0) (BoxInt 256)))
                  (ite
                   (= @lb3 (BoxInt 16))
                   ;; def=FStar.Int.fsti(30,11-30,18); use=FStar.Int.fst(25,3-34,13)
                   (or
                    label_5
                    ;; def=FStar.Int.fsti(30,11-30,18); use=FStar.Int.fst(25,3-34,13)
                    (= (Prims.pow2 @x0) (BoxInt 65536)))
                   (ite
                    (= @lb3 (BoxInt 31))
                    ;; def=FStar.Int.fsti(31,11-31,23); use=FStar.Int.fst(25,3-34,13)
                    (or
                     label_6
                     ;; def=FStar.Int.fsti(31,11-31,23); use=FStar.Int.fst(25,3-34,13)
                     (= (Prims.pow2 @x0) (BoxInt 2147483648)))
                    (ite
                     (= @lb3 (BoxInt 32))
                     ;; def=FStar.Int.fsti(32,11-32,23); use=FStar.Int.fst(25,3-34,13)
                     (or
                      label_7
                      ;; def=FStar.Int.fsti(32,11-32,23); use=FStar.Int.fst(25,3-34,13)
                      (= (Prims.pow2 @x0) (BoxInt 4294967296)))
                     (ite
                      (= @lb3 (BoxInt 63))
                      ;; def=FStar.Int.fsti(33,11-33,32); use=FStar.Int.fst(25,3-34,13)
                      (or
                       label_8
                       ;; def=FStar.Int.fsti(33,11-33,32); use=FStar.Int.fst(25,3-34,13)
                       (= (Prims.pow2 @x0) (BoxInt 9223372036854775808)))
                      (implies
                       (= @lb3 (BoxInt 64))
                       ;; def=FStar.Int.fsti(34,11-34,33); use=FStar.Int.fst(25,3-34,13)
                       (or
                        label_9
                        ;; def=FStar.Int.fsti(34,11-34,33); use=FStar.Int.fst(25,3-34,13)
                        (= (Prims.pow2 @x0) (BoxInt 18446744073709551616)))))))))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(25,3-34,13)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(25,3-34,13)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(25,3-34,13)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(25,3-34,13)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.Int.fst(25,3-34,13)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(368,4-368,99); use=FStar.Int.fst(25,3-34,13)
             (forall ((@x3 Term))
              (! (implies
                ;; def=Prims.fst(368,75-368,81); use=FStar.Int.fst(25,3-34,13)
                (Valid
                 ;; def=Prims.fst(368,75-368,81); use=FStar.Int.fst(25,3-34,13)
                 (ApplyTT @x1 @x3))
                ;; def=Prims.fst(368,86-368,89); use=FStar.Int.fst(25,3-34,13)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.Int.fst(25,3-34,13)
                 (ApplyTT @x2 @x3)))
               :weight 0
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.Int.fst(25,3-34,13)
            (and
             (implies
              ;; def=FStar.Int.fst(24,16-26,6); use=FStar.Int.fst(25,9-26,6)
              (= @x0 (BoxInt 0))
              ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fst(26,11-26,22)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 Prims.unit)
                  ;; def=FStar.Int.fst(26,23-26,36); use=FStar.Int.fst(26,11-26,22)
                  (= (Prims.pow2 (BoxInt 0)) (BoxInt 1)))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(26,11-26,22)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(26,11-26,22)
                  (ApplyTT @x2 @x3)))
                :qid @query.5)))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.Int.fst(25,3-34,13)
              (not
               ;; def=FStar.Int.fst(24,16-26,6); use=FStar.Int.fst(25,9-26,6)
               (= @x0 (BoxInt 0)))
              ;; def=Prims.fst(355,2-355,39); use=FStar.Int.fst(25,3-34,13)
              (and
               (implies
                ;; def=FStar.Int.fst(24,16-27,6); use=FStar.Int.fst(25,9-27,6)
                (= @x0 (BoxInt 1))
                ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fst(27,11-27,22)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Prims.unit)
                    ;; def=FStar.Int.fst(27,23-27,36); use=FStar.Int.fst(27,11-27,22)
                    (= (Prims.pow2 (BoxInt 1)) (BoxInt 2)))
                   ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(27,11-27,22)
                   (Valid
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(27,11-27,22)
                    (ApplyTT @x2 @x3)))
                  :qid @query.6)))
               (implies
                ;; def=Prims.fst(355,19-355,21); use=FStar.Int.fst(25,3-34,13)
                (not
                 ;; def=FStar.Int.fst(24,16-27,6); use=FStar.Int.fst(25,9-27,6)
                 (= @x0 (BoxInt 1)))
                ;; def=Prims.fst(355,2-355,39); use=FStar.Int.fst(25,3-34,13)
                (and
                 (implies
                  ;; def=FStar.Int.fst(24,16-28,6); use=FStar.Int.fst(25,9-28,6)
                  (= @x0 (BoxInt 8))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fst(28,11-28,22)
                  (forall ((@x3 Term))
                   (! (implies
                     (and
                      (HasType @x3 Prims.unit)
                      ;; def=FStar.Int.fst(28,23-28,38); use=FStar.Int.fst(28,11-28,22)
                      (= (Prims.pow2 (BoxInt 8)) (BoxInt 256)))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(28,11-28,22)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(28,11-28,22)
                      (ApplyTT @x2 @x3)))
                    :qid @query.7)))
                 (implies
                  ;; def=Prims.fst(355,19-355,21); use=FStar.Int.fst(25,3-34,13)
                  (not
                   ;; def=FStar.Int.fst(24,16-28,6); use=FStar.Int.fst(25,9-28,6)
                   (= @x0 (BoxInt 8)))
                  ;; def=Prims.fst(355,2-355,39); use=FStar.Int.fst(25,3-34,13)
                  (and
                   (implies
                    ;; def=FStar.Int.fst(24,16-29,7); use=FStar.Int.fst(25,9-29,7)
                    (= @x0 (BoxInt 16))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fst(29,11-29,22)
                    (forall ((@x3 Term))
                     (! (implies
                       (and
                        (HasType @x3 Prims.unit)
                        ;; def=FStar.Int.fst(29,23-29,41); use=FStar.Int.fst(29,11-29,22)
                        (= (Prims.pow2 (BoxInt 16)) (BoxInt 65536)))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(29,11-29,22)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(29,11-29,22)
                        (ApplyTT @x2 @x3)))
                      :qid @query.8)))
                   (implies
                    ;; def=Prims.fst(355,19-355,21); use=FStar.Int.fst(25,3-34,13)
                    (not
                     ;; def=FStar.Int.fst(24,16-29,7); use=FStar.Int.fst(25,9-29,7)
                     (= @x0 (BoxInt 16)))
                    ;; def=Prims.fst(355,2-355,39); use=FStar.Int.fst(25,3-34,13)
                    (and
                     (implies
                      ;; def=FStar.Int.fst(24,16-30,7); use=FStar.Int.fst(25,9-30,7)
                      (= @x0 (BoxInt 31))
                      ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fst(30,11-30,22)
                      (forall ((@x3 Term))
                       (! (implies
                         (and
                          (HasType @x3 Prims.unit)
                          ;; def=FStar.Int.fst(30,23-30,46); use=FStar.Int.fst(30,11-30,22)
                          (= (Prims.pow2 (BoxInt 31)) (BoxInt 2147483648)))
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(30,11-30,22)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(30,11-30,22)
                          (ApplyTT @x2 @x3)))
                        :qid @query.9)))
                     (implies
                      ;; def=Prims.fst(355,19-355,21); use=FStar.Int.fst(25,3-34,13)
                      (not
                       ;; def=FStar.Int.fst(24,16-30,7); use=FStar.Int.fst(25,9-30,7)
                       (= @x0 (BoxInt 31)))
                      ;; def=Prims.fst(355,2-355,39); use=FStar.Int.fst(25,3-34,13)
                      (and
                       (implies
                        ;; def=FStar.Int.fst(24,16-31,7); use=FStar.Int.fst(25,9-31,7)
                        (= @x0 (BoxInt 32))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fst(31,11-31,22)
                        (forall ((@x3 Term))
                         (! (implies
                           (and
                            (HasType @x3 Prims.unit)
                            ;; def=FStar.Int.fst(31,23-31,46); use=FStar.Int.fst(31,11-31,22)
                            (= (Prims.pow2 (BoxInt 32)) (BoxInt 4294967296)))
                           ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(31,11-31,22)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(31,11-31,22)
                            (ApplyTT @x2 @x3)))
                          :qid @query.10)))
                       (implies
                        ;; def=Prims.fst(355,19-355,21); use=FStar.Int.fst(25,3-34,13)
                        (not
                         ;; def=FStar.Int.fst(24,16-31,7); use=FStar.Int.fst(25,9-31,7)
                         (= @x0 (BoxInt 32)))
                        ;; def=Prims.fst(355,2-355,39); use=FStar.Int.fst(25,3-34,13)
                        (and
                         (implies
                          ;; def=FStar.Int.fst(24,16-32,7); use=FStar.Int.fst(25,9-32,7)
                          (= @x0 (BoxInt 63))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fst(32,11-32,22)
                          (forall ((@x3 Term))
                           (! (implies
                             (and
                              (HasType @x3 Prims.unit)
                              ;; def=FStar.Int.fst(32,23-32,55); use=FStar.Int.fst(32,11-32,22)
                              (= (Prims.pow2 (BoxInt 63)) (BoxInt 9223372036854775808)))
                             ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(32,11-32,22)
                             (Valid
                              ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(32,11-32,22)
                              (ApplyTT @x2 @x3)))
                            :qid @query.11)))
                         (implies
                          ;; def=Prims.fst(355,19-355,21); use=FStar.Int.fst(25,3-34,13)
                          (not
                           ;; def=FStar.Int.fst(24,16-32,7); use=FStar.Int.fst(25,9-32,7)
                           (= @x0 (BoxInt 63)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.Int.fst(25,3-34,13)
                          (and
                           (implies
                            ;; def=FStar.Int.fst(24,16-33,7); use=FStar.Int.fst(25,9-33,7)
                            (= @x0 (BoxInt 64))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fst(33,11-33,22)
                            (forall ((@x3 Term))
                             (! (implies
                               (and
                                (HasType @x3 Prims.unit)
                                ;; def=FStar.Int.fst(33,23-33,56); use=FStar.Int.fst(33,11-33,22)
                                (= (Prims.pow2 (BoxInt 64)) (BoxInt 18446744073709551616)))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(33,11-33,22)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fst(33,11-33,22)
                                (ApplyTT @x2 @x3)))
                              :qid @query.12)))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.Int.fst(25,3-34,13)
                            (not
                             ;; def=FStar.Int.fst(24,16-33,7); use=FStar.Int.fst(25,9-33,7)
                             (= @x0 (BoxInt 64)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.Int.fst(25,3-34,13)
                            (forall ((@x3 Term))
                             (! (implies
                               (and
                                (HasType @x3 Prims.int)
                                ;; def=FStar.Int.fst(24,16-34,6); use=FStar.Int.fst(25,9-34,6)
                                (= @x0 @x3))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fst(25,3-34,13)
                               (forall ((@x4 Term))
                                (! (implies
                                  (HasType @x4 Prims.unit)
                                  ;; def=Prims.fst(419,90-419,102); use=FStar.Int.fst(25,3-34,13)
                                  (Valid
                                   ;; def=Prims.fst(419,90-419,102); use=FStar.Int.fst(25,3-34,13)
                                   (ApplyTT @x2 @x4)))
                                 :qid @query.14)))
                              :qid @query.13)))))))))))))))))))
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

; QUERY ID: (FStar.Int.pow2_values, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos). (* - Could not prove post-condition *) n - 1 >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let max_int’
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
      (HasType @x0 Prims.pos)
      ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(40,37-40,42)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(40,37-40,42)
       (>= (BoxInt_proj_0 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.max_int, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos). (* - Could not prove post-condition *) n - 1 >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let min_int’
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
      (HasType @x0 Prims.pos)
      ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(41,40-41,45)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(41,40-41,45)
       (>= (BoxInt_proj_0 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.min_int, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.abs (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_Minus (Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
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
; Equation for Prims.abs
;;; Fact-ids: Name Prims.abs; Namespace Prims
(assert
 (! ;; def=Prims.fst(679,4-679,7); use=Prims.fst(679,4-679,7)
  (forall ((@x0 Term))
   (! (=
     (Prims.abs @x0)
     (let ((@lb1 (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))))
      (ite (= @lb1 (BoxBool true)) @x0 (Prims.op_Minus @x0))))
    :pattern ((Prims.abs @x0))
    :qid equation_Prims.abs))
  :named equation_Prims.abs))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Prims.op_GreaterThanOrEqual @x0 @x1)
     (BoxBool (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_GreaterThanOrEqual))
  :named primitive_Prims.op_GreaterThanOrEqual))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (= (Prims.op_Minus @x0) (BoxInt (- (BoxInt_proj_0 @x0))))
    :pattern ((Prims.op_Minus @x0))
    :qid primitive_Prims.op_Minus))
  :named primitive_Prims.op_Minus))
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
;;; Fact-ids: Name Prims.abs; Namespace Prims
(assert
 (! ;; def=Prims.fst(679,4-679,7); use=Prims.fst(679,4-679,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.abs @x0) Prims.int))
    :pattern ((Prims.abs @x0))
    :qid typing_Prims.abs))
  :named typing_Prims.abs))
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
; free var typing
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid typing_Prims.op_GreaterThanOrEqual))
  :named typing_Prims.op_GreaterThanOrEqual))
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
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.op_Minus @x0) Prims.int))
    :pattern ((Prims.op_Minus @x0))
    :qid typing_Prims.op_Minus))
  :named typing_Prims.op_Minus))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Prims.int) (b: Prims.int{b <> 0}).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post Prims.int).
;     (forall (x: Prims.int). {:pattern Prims.guard_free (k x)} k x) ==>
;     ((a >= 0 && b < 0 || a < 0 && b >= 0) == true ==> Prims.abs b <> 0) /\
;     (~((a >= 0 && b < 0 || a < 0 && b >= 0) = true) ==>
;       (forall (b: Prims.bool). (a >= 0 && b < 0 || a < 0 && b >= 0) == b ==> Prims.abs b <> 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_Slash_Subtraction’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.int))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Int.fsti(53,2-54,20)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Int.fsti(53,2-54,20)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Int.fsti(53,2-54,20)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Int.fsti(53,2-54,20)
         (and
          (implies
           ;; def=FStar.Int.fsti(53,5-53,43); use=FStar.Int.fsti(53,5-53,43)
           (=
            (Prims.op_BarBar
             (Prims.op_AmpAmp
              (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))
              (Prims.op_LessThan @x1 (BoxInt 0)))
             (Prims.op_AmpAmp
              (Prims.op_LessThan @x0 (BoxInt 0))
              (Prims.op_GreaterThanOrEqual @x1 (BoxInt 0))))
            (BoxBool true))
           ;; def=Prims.fst(648,22-648,28); use=FStar.Int.fsti(53,60-53,65)
           (or
            label_1
            ;; def=Prims.fst(648,22-648,28); use=FStar.Int.fsti(53,60-53,65)
            (not (= (Prims.abs @x1) (BoxInt 0)))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Int.fsti(53,2-54,20)
           (not
            ;; def=FStar.Int.fsti(53,5-53,43); use=FStar.Int.fsti(53,5-53,43)
            (=
             (Prims.op_BarBar
              (Prims.op_AmpAmp
               (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))
               (Prims.op_LessThan @x1 (BoxInt 0)))
              (Prims.op_AmpAmp
               (Prims.op_LessThan @x0 (BoxInt 0))
               (Prims.op_GreaterThanOrEqual @x1 (BoxInt 0))))
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Int.fsti(53,2-54,20)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.bool)
               ;; def=FStar.Int.fsti(53,6-54,20); use=FStar.Int.fsti(53,6-54,20)
               (=
                (Prims.op_BarBar
                 (Prims.op_AmpAmp
                  (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))
                  (Prims.op_LessThan @x1 (BoxInt 0)))
                 (Prims.op_AmpAmp
                  (Prims.op_LessThan @x0 (BoxInt 0))
                  (Prims.op_GreaterThanOrEqual @x1 (BoxInt 0))))
                @x3))
              ;; def=Prims.fst(648,22-648,28); use=FStar.Int.fsti(54,15-54,20)
              (or
               label_2
               ;; def=Prims.fst(648,22-648,28); use=FStar.Int.fsti(54,15-54,20)
               (not (= (Prims.abs @x1) (BoxInt 0)))))
             :qid @query.3)))))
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

; QUERY ID: (FStar.Int.op_Slash_Subtraction, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
; function token typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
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
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6f861454c283cab7fef581bd2f2d57c5 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_6f861454c283cab7fef581bd2f2d57c5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(57,26-57,46); use=FStar.Int.fsti(57,26-57,46)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.fsti(57,33-57,36)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.fsti(57,39-57,44)
      (= (Prims.op_Modulus @x1 (BoxInt 2)) (BoxInt 0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
    :qid refinement_interpretation_Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
  :named refinement_interpretation_Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
; haseq for Tm_refine_6f861454c283cab7fef581bd2f2d57c5
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_6f861454c283cab7fef581bd2f2d57c5))
; Encoding query formula : forall (v: Prims.int) (p: Prims.int{p > 0 /\ p % 2 = 0}).
;   (* - Could not prove post-condition *) p > 0 /\ p % 2 = 0 ==> p <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_At_Percent’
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
       (HasType @x0 Prims.int)
       (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
       ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.fsti(58,14-58,15)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.fsti(58,14-58,15)
       (= (Prims.op_Modulus @x1 (BoxInt 2)) (BoxInt 0)))
      ;; def=Prims.fst(648,22-648,28); use=FStar.Int.fsti(58,14-58,15)
      (or
       label_1
       ;; def=Prims.fst(648,22-648,28); use=FStar.Int.fsti(58,14-58,15)
       (not (= @x1 (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.op_At_Percent, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.fits (Term Term) Term)
(declare-fun FStar.Int.max_int (Term) Term)
(declare-fun FStar.Int.min_int (Term) Term)
(declare-fun FStar.Int.size (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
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
; Equation for FStar.Int.fits
;;; Fact-ids: Name FStar.Int.fits; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(43,4-43,8); use=FStar.Int.fsti(43,4-43,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.fits @x0 @x1)
     (Prims.op_AmpAmp
      (Prims.op_LessThanOrEqual (FStar.Int.min_int @x1) @x0)
      (Prims.op_LessThanOrEqual @x0 (FStar.Int.max_int @x1))))
    :pattern ((FStar.Int.fits @x0 @x1))
    :qid equation_FStar.Int.fits))
  :named equation_FStar.Int.fits))
; Equation for FStar.Int.max_int
;;; Fact-ids: Name FStar.Int.max_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(40,4-40,11); use=FStar.Int.fsti(40,4-40,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Int.max_int @x0)
     (Prims.op_Subtraction (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt 1)))
    :pattern ((FStar.Int.max_int @x0))
    :qid equation_FStar.Int.max_int))
  :named equation_FStar.Int.max_int))
; Equation for FStar.Int.min_int
;;; Fact-ids: Name FStar.Int.min_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(41,4-41,11); use=FStar.Int.fsti(41,4-41,11)
  (forall ((@x0 Term))
   (! (= (FStar.Int.min_int @x0) (Prims.op_Minus (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1)))))
    :pattern ((FStar.Int.min_int @x0))
    :qid equation_FStar.Int.min_int))
  :named equation_FStar.Int.min_int))
; Equation for FStar.Int.size
;;; Fact-ids: Name FStar.Int.size; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(44,4-44,8); use=FStar.Int.fsti(44,4-44,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Int.size @x0 @x1) (Prims.b2t (FStar.Int.fits @x0 @x1)))
    :pattern ((FStar.Int.size @x0 @x1))
    :qid equation_FStar.Int.size))
  :named equation_FStar.Int.size))
; Lemma: FStar.Int.pow2_values
;;; Fact-ids: Name FStar.Int.pow2_values; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.Int.fsti(27,11-27,14); use=FStar.Int.fst(24,4-24,15)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.Int.fsti(28,11-28,14); use=FStar.Int.fst(24,4-24,15)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.Int.fsti(29,11-29,16); use=FStar.Int.fst(24,4-24,15)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.Int.fsti(30,11-30,18); use=FStar.Int.fst(24,4-24,15)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.Int.fsti(31,11-31,23); use=FStar.Int.fst(24,4-24,15)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.Int.fsti(32,11-32,23); use=FStar.Int.fst(24,4-24,15)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.Int.fsti(33,11-33,32); use=FStar.Int.fst(24,4-24,15)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (implies
              (= @lb1 (BoxInt 64))
              ;; def=FStar.Int.fsti(34,11-34,33); use=FStar.Int.fst(24,4-24,15)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.Int.pow2_values))
  :named lemma_FStar.Int.pow2_values))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
; free var typing
;;; Fact-ids: Name FStar.Int.fits; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(43,4-43,8); use=FStar.Int.fsti(43,4-43,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     (HasType (FStar.Int.fits @x0 @x1) Prims.bool))
    :pattern ((FStar.Int.fits @x0 @x1))
    :qid typing_FStar.Int.fits))
  :named typing_FStar.Int.fits))
; free var typing
;;; Fact-ids: Name FStar.Int.max_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(40,4-40,11); use=FStar.Int.fsti(40,4-40,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.max_int @x0) Prims.int))
    :pattern ((FStar.Int.max_int @x0))
    :qid typing_FStar.Int.max_int))
  :named typing_FStar.Int.max_int))
; free var typing
;;; Fact-ids: Name FStar.Int.min_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(41,4-41,11); use=FStar.Int.fsti(41,4-41,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.min_int @x0) Prims.int))
    :pattern ((FStar.Int.min_int @x0))
    :qid typing_FStar.Int.min_int))
  :named typing_FStar.Int.min_int))
; free var typing
;;; Fact-ids: Name FStar.Int.size; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(44,4-44,8); use=FStar.Int.fsti(44,4-44,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     (HasType (FStar.Int.size @x0 @x1) Prims.prop))
    :pattern ((FStar.Int.size @x0 @x1))
    :qid typing_FStar.Int.size))
  :named typing_FStar.Int.size))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos). (* - Could not prove post-condition *) FStar.Int.size 0 n
; Context: While encoding a query
; While typechecking the top-level declaration ‘let zero’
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
      (HasType @x0 Prims.pos)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(62,35-62,36)
      (or
       label_1
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(62,35-62,36)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(62,35-62,36)
        (FStar.Int.size (BoxInt 0) @x0))))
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

; QUERY ID: (FStar.Int.zero, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(66,20-66,36); use=FStar.Int.fsti(66,20-66,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3))
  :named refinement_kinding_Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(66,20-66,36); use=FStar.Int.fsti(66,20-66,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Int.fsti(66,27-66,34); use=FStar.Int.fsti(66,27-66,34)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x2 (BoxInt 1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x2)))
    :qid refinement_interpretation_Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3))
  :named refinement_interpretation_Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3))
; haseq for Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(66,20-66,36); use=FStar.Int.fsti(66,20-66,36)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x0))))
    :qid haseqTm_refine_cf74cf5c1e7834b84db9cc7ebce886a3))
  :named haseqTm_refine_cf74cf5c1e7834b84db9cc7ebce886a3))
; Encoding query formula : forall (n: Prims.pos) (p: Prims.nat{p < n - 1}).
;   (* - Could not prove post-condition *)
;   n - 2 >= 0 /\
;   (forall (return_val: Prims.nat).
;       return_val == n - 2 ==>
;       p <= n - 2 /\
;       (forall (pure_result: Prims.unit).
;           Prims.pow2 p <= Prims.pow2 (n - 2) ==>
;           Prims.pow2 p > 0 ==> FStar.Int.size (Prims.pow2 p) n))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pow2_n’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_cf74cf5c1e7834b84db9cc7ebce886a3 @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(67,2-67,34)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(67,17-67,24)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(67,17-67,24)
        (>= (BoxInt_proj_0 (Prims.op_Subtraction @x0 (BoxInt 2))) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(67,2-67,34)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.nat)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(67,2-67,34)
           (= @x2 (Prims.op_Subtraction @x0 (BoxInt 2))))
          ;; def=Prims.fst(409,29-409,97); use=FStar.Int.fsti(67,2-67,16)
          (and
           ;; def=FStar.Math.Lemmas.fsti(151,12-151,20); use=FStar.Int.fsti(67,2-67,16)
           (or
            label_2
            ;; def=FStar.Math.Lemmas.fsti(151,12-151,20); use=FStar.Int.fsti(67,2-67,16)
            (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x0 (BoxInt 2)))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fsti(67,2-67,16)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.unit)
               ;; def=FStar.Math.Lemmas.fsti(152,12-152,30); use=FStar.Int.fsti(67,2-67,16)
               (<=
                (BoxInt_proj_0 (Prims.pow2 @x1))
                (BoxInt_proj_0 (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 2)))))
               ;; def=Prims.fst(645,18-645,23); use=FStar.Int.fsti(67,28-67,34)
               (> (BoxInt_proj_0 (Prims.pow2 @x1)) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(67,28-67,34)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(67,28-67,34)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(67,28-67,34)
                (FStar.Int.size (Prims.pow2 @x1) @x0))))
             :qid @query.2))))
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

; QUERY ID: (FStar.Int.pow2_n, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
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
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(69,19-69,34); use=FStar.Int.fsti(69,19-69,34)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb)
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      ;; def=FStar.Int.fsti(69,27-69,32); use=FStar.Int.fsti(69,27-69,32)
      (< (BoxInt_proj_0 (BoxInt 1)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb))
    :qid refinement_interpretation_Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb))
  :named refinement_interpretation_Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb))
; haseq for Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb))
   (Valid (Prims.hasEq U_zero Prims.pos)))
  :named haseqTm_refine_4fe9a5df27ca5859eef8add9fc6819fb))

; Encoding query formula : forall (n: Prims.pos{1 < n}) (m: Prims.nat{m < n}).
;   (* - Could not prove post-condition *)
;   n - 1 >= 0 /\
;   (forall (return_val: Prims.nat).
;       return_val == n - 1 ==>
;       m <= n - 1 /\
;       (forall (pure_result: Prims.unit).
;           Prims.pow2 m <= Prims.pow2 (n - 1) ==> FStar.Int.size (Prims.pow2 m - 1) n))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pow2_minus_one’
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
       (HasType @x0 Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb)
       (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(70,2-71,12)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(70,17-70,24)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(70,17-70,24)
        (>= (BoxInt_proj_0 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(70,2-71,12)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.nat)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(70,2-71,12)
           (= @x2 (Prims.op_Subtraction @x0 (BoxInt 1))))
          ;; def=Prims.fst(409,29-409,97); use=FStar.Int.fsti(70,2-70,16)
          (and
           ;; def=FStar.Math.Lemmas.fsti(151,12-151,20); use=FStar.Int.fsti(70,2-70,16)
           (or
            label_2
            ;; def=FStar.Math.Lemmas.fsti(151,12-151,20); use=FStar.Int.fsti(70,2-70,16)
            (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x0 (BoxInt 1)))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fsti(70,2-70,16)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.unit)
               ;; def=FStar.Math.Lemmas.fsti(152,12-152,30); use=FStar.Int.fsti(70,2-70,16)
               (<=
                (BoxInt_proj_0 (Prims.pow2 @x1))
                (BoxInt_proj_0 (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))))))
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(71,2-71,12)
              (or
               label_3
               ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(71,2-71,12)
               (Valid
                ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(71,2-71,12)
                (FStar.Int.size (Prims.op_Subtraction (Prims.pow2 @x1) (BoxInt 1)) @x0))))
             :qid @query.2))))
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

; QUERY ID: (FStar.Int.pow2_minus_one, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb () Term)
; haseq for Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb
;;; Fact-ids: Name FStar.Int.pow2_minus_one; Namespace FStar.Int
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb))
   (Valid (Prims.hasEq U_zero Prims.pos)))
  :named haseqTm_refine_4fe9a5df27ca5859eef8add9fc6819fb))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int.pow2_minus_one; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(69,19-69,34); use=FStar.Int.fsti(69,19-69,34)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb)
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      ;; def=FStar.Int.fsti(69,27-69,32); use=FStar.Int.fsti(69,27-69,32)
      (< (BoxInt_proj_0 (BoxInt 1)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb))
    :qid refinement_interpretation_Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb))
  :named refinement_interpretation_Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb))
; refinement kinding
;;; Fact-ids: Name FStar.Int.pow2_minus_one; Namespace FStar.Int
(assert
 (! (HasType Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos{1 < n}). (* - Could not prove post-condition *) FStar.Int.size 1 n
; Context: While encoding a query
; While typechecking the top-level declaration ‘let one’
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
      (HasType @x0 Tm_refine_4fe9a5df27ca5859eef8add9fc6819fb)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(73,41-73,42)
      (or
       label_1
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(73,41-73,42)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(73,41-73,42)
        (FStar.Int.size (BoxInt 1) @x0))))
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

; QUERY ID: (FStar.Int.one, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos). (* - Could not prove post-condition *) FStar.Int.size -1 n
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ones’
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
      (HasType @x0 Prims.pos)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(77,35-77,37)
      (or
       label_1
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(77,35-77,37)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(77,35-77,37)
        (FStar.Int.size (BoxInt -1) @x0))))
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

; QUERY ID: (FStar.Int.ones, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.int_t (Term) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Tm_refine_c156ecc6eab05d1687a383ef171435eb (Term) Term)
; Equation for FStar.Int.int_t
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,5-47,10); use=FStar.Int.fsti(47,5-47,10)
  (forall ((@x0 Term))
   (! (= (FStar.Int.int_t @x0) (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0))
    :pattern ((FStar.Int.int_t @x0))
    :qid equation_FStar.Int.int_t))
  :named equation_FStar.Int.int_t))
; haseq for Tm_refine_c156ecc6eab05d1687a383ef171435eb
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0))))
    :qid haseqTm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named haseqTm_refine_c156ecc6eab05d1687a383ef171435eb))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(47,27-47,35)
      (Valid
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(47,27-47,35)
       (FStar.Int.size @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x2)))
    :qid refinement_interpretation_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named refinement_interpretation_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
; refinement kinding
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named refinement_kinding_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
; free var typing
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,5-47,10); use=FStar.Int.fsti(47,5-47,10)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.int_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.Int.int_t @x0))
    :qid typing_FStar.Int.int_t))
  :named typing_FStar.Int.int_t))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.Int.int_t n)).
;     a < FStar.Int.max_int n /\ (forall (pure_result: FStar.Int.int_t n). p pure_result) ==>
;     FStar.Int.size (a + 1) n /\
;     (forall (return_val: FStar.Int.int_t n). return_val == a + 1 ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let incr’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero (FStar.Int.int_t @x0)))
          ;; def=FStar.Int.fsti(82,16-82,37); use=FStar.Int.fsti(83,4-83,9)
          (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Int.max_int @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fsti(83,4-83,9)
          (forall ((@x3 Term))
           (! (implies
             (or label_1 (HasType @x3 (FStar.Int.int_t @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(83,4-83,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(83,4-83,9)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(83,4-83,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(83,4-83,9)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(83,4-83,9)
         (and
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(83,4-83,9)
          (or
           label_2
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(83,4-83,9)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(83,4-83,9)
            (FStar.Int.size (Prims.op_Addition @x1 (BoxInt 1)) @x0)))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(83,4-83,9)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.Int.int_t @x0))
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(83,4-83,9)
              (= @x3 (Prims.op_Addition @x1 (BoxInt 1))))
             ;; def=Prims.fst(322,46-322,58); use=FStar.Int.fsti(83,4-83,9)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=FStar.Int.fsti(83,4-83,9)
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.incr, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.Int.int_t n)).
;     a > FStar.Int.min_int n /\ (forall (pure_result: FStar.Int.int_t n). p pure_result) ==>
;     FStar.Int.size (a - 1) n /\
;     (forall (return_val: FStar.Int.int_t n). return_val == a - 1 ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let decr’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero (FStar.Int.int_t @x0)))
          ;; def=FStar.Int.fsti(87,16-87,37); use=FStar.Int.fsti(88,4-88,9)
          (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Int.min_int @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fsti(88,4-88,9)
          (forall ((@x3 Term))
           (! (implies
             (or label_1 (HasType @x3 (FStar.Int.int_t @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(88,4-88,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(88,4-88,9)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(88,4-88,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(88,4-88,9)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(88,4-88,9)
         (and
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(88,4-88,9)
          (or
           label_2
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(88,4-88,9)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(88,4-88,9)
            (FStar.Int.size (Prims.op_Subtraction @x1 (BoxInt 1)) @x0)))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(88,4-88,9)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.Int.int_t @x0))
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(88,4-88,9)
              (= @x3 (Prims.op_Subtraction @x1 (BoxInt 1))))
             ;; def=Prims.fst(322,46-322,58); use=FStar.Int.fsti(88,4-88,9)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=FStar.Int.fsti(88,4-88,9)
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.decr, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n).
;   (* - Could not prove post-condition *)
;   n - 1 >= 0 /\
;   (forall (return_val: Prims.nat).
;       return_val == n - 1 ==>
;       (forall (any_result: Prims.pos).
;           Prims.pow2 (n - 1) == any_result ==>
;           (Prims.pow2 (n - 1) > 0 ==> Prims.pow2 (n - 1) <> 0) /\
;           (forall (return_val: Prims.nonzero).
;               return_val == Prims.pow2 (n - 1) ==>
;               Prims.pow2 (n - 1) == return_val ==>
;               (forall (any_result: Prims.int).
;                   (a + 1) % Prims.pow2 (n - 1) == any_result ==>
;                   FStar.Int.size ((a + 1) % Prims.pow2 (n - 1)) n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let incr_mod’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(91,2-91,24)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(91,18-91,23)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(91,18-91,23)
        (>= (BoxInt_proj_0 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(91,2-91,24)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.nat)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(91,2-91,24)
           (= @x2 (Prims.op_Subtraction @x0 (BoxInt 1))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(91,2-91,24)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.pos)
              ;; def=Prims.fst(659,23-659,30); use=FStar.Int.fsti(91,10-91,24)
              (= (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))) @x3))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(91,2-91,24)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.Int.fsti(91,12-91,24)
               (>
                (BoxInt_proj_0 (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))))
                (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(648,22-648,28); use=FStar.Int.fsti(91,12-91,24)
               (or
                label_2
                ;; def=Prims.fst(648,22-648,28); use=FStar.Int.fsti(91,12-91,24)
                (not (= (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(91,2-91,24)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.nonzero)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(91,2-91,24)
                  (= @x4 (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))))
                  ;; def=FStar.Int.fsti(91,2-91,24); use=FStar.Int.fsti(91,2-91,24)
                  (= (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))) @x4))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(91,2-91,24)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.int)
                     ;; def=FStar.Int.fsti(90,40-91,24); use=FStar.Int.fsti(91,2-91,24)
                     (=
                      (Prims.op_Modulus
                       (Prims.op_Addition @x1 (BoxInt 1))
                       (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))))
                      @x5))
                    ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(91,2-91,24)
                    (or
                     label_3
                     ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(91,2-91,24)
                     (Valid
                      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(91,2-91,24)
                      (FStar.Int.size
                       (Prims.op_Modulus
                        (Prims.op_Addition @x1 (BoxInt 1))
                        (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))))
                       @x0))))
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

; QUERY ID: (FStar.Int.incr_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n).
;   (* - Could not prove post-condition *)
;   n - 1 >= 0 /\
;   (forall (return_val: Prims.nat).
;       return_val == n - 1 ==>
;       (forall (any_result: Prims.pos).
;           Prims.pow2 (n - 1) == any_result ==>
;           (Prims.pow2 (n - 1) > 0 ==> Prims.pow2 (n - 1) <> 0) /\
;           (forall (return_val: Prims.nonzero).
;               return_val == Prims.pow2 (n - 1) ==>
;               Prims.pow2 (n - 1) == return_val ==>
;               (forall (any_result: Prims.int).
;                   (a - 1) % Prims.pow2 (n - 1) == any_result ==>
;                   FStar.Int.size ((a - 1) % Prims.pow2 (n - 1)) n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let decr_mod’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(94,2-94,24)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(94,18-94,23)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(94,18-94,23)
        (>= (BoxInt_proj_0 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(94,2-94,24)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.nat)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(94,2-94,24)
           (= @x2 (Prims.op_Subtraction @x0 (BoxInt 1))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(94,2-94,24)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.pos)
              ;; def=Prims.fst(659,23-659,30); use=FStar.Int.fsti(94,10-94,24)
              (= (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))) @x3))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(94,2-94,24)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.Int.fsti(94,12-94,24)
               (>
                (BoxInt_proj_0 (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))))
                (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(648,22-648,28); use=FStar.Int.fsti(94,12-94,24)
               (or
                label_2
                ;; def=Prims.fst(648,22-648,28); use=FStar.Int.fsti(94,12-94,24)
                (not (= (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(94,2-94,24)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.nonzero)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(94,2-94,24)
                  (= @x4 (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))))
                  ;; def=FStar.Int.fsti(94,2-94,24); use=FStar.Int.fsti(94,2-94,24)
                  (= (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))) @x4))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(94,2-94,24)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.int)
                     ;; def=FStar.Int.fsti(93,40-94,24); use=FStar.Int.fsti(94,2-94,24)
                     (=
                      (Prims.op_Modulus
                       (Prims.op_Subtraction @x1 (BoxInt 1))
                       (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))))
                      @x5))
                    ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(94,2-94,24)
                    (or
                     label_3
                     ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(94,2-94,24)
                     (Valid
                      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(94,2-94,24)
                      (FStar.Int.size
                       (Prims.op_Modulus
                        (Prims.op_Subtraction @x1 (BoxInt 1))
                        (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))))
                       @x0))))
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

; QUERY ID: (FStar.Int.decr_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n) (b: FStar.Int.int_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.Int.int_t n)).
;     FStar.Int.size (a + b) n /\ (forall (pure_result: FStar.Int.int_t n). p pure_result) ==>
;     FStar.Int.size (a + b) n /\
;     (forall (return_val: FStar.Int.int_t n). return_val == a + b ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add’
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
       (HasType @x1 (FStar.Int.int_t @x0))
       (HasType @x2 (FStar.Int.int_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero (FStar.Int.int_t @x0)))
          ;; def=FStar.Int.fsti(99,16-99,32); use=FStar.Int.fsti(101,4-101,9)
          (Valid
           ;; def=FStar.Int.fsti(99,16-99,32); use=FStar.Int.fsti(101,4-101,9)
           (FStar.Int.size (Prims.op_Addition @x1 @x2) @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fsti(101,4-101,9)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 (FStar.Int.int_t @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(101,4-101,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(101,4-101,9)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(101,4-101,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(101,4-101,9)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(101,4-101,9)
         (and
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(101,4-101,9)
          (or
           label_2
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(101,4-101,9)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(101,4-101,9)
            (FStar.Int.size (Prims.op_Addition @x1 @x2) @x0)))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(101,4-101,9)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.Int.int_t @x0))
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(101,4-101,9)
              (= @x4 (Prims.op_Addition @x1 @x2)))
             ;; def=Prims.fst(322,46-322,58); use=FStar.Int.fsti(101,4-101,9)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=FStar.Int.fsti(101,4-101,9)
              (ApplyTT @x3 @x4)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.add, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.op_At_Percent (Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Tm_refine_6f861454c283cab7fef581bd2f2d57c5 () Term)
; Equation for FStar.Int.op_At_Percent
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(57,4-57,17); use=FStar.Int.fsti(57,4-57,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.op_At_Percent @x0 @x1)
     (let
       ((@lb2
         (Prims.op_GreaterThanOrEqual (Prims.op_Modulus @x0 @x1) (Prims.op_Division @x1 (BoxInt 2)))))
      (ite
       (= @lb2 (BoxBool true))
       (Prims.op_Subtraction (Prims.op_Modulus @x0 @x1) @x1)
       (Prims.op_Modulus @x0 @x1))))
    :pattern ((FStar.Int.op_At_Percent @x0 @x1))
    :qid equation_FStar.Int.op_At_Percent))
  :named equation_FStar.Int.op_At_Percent))
; haseq for Tm_refine_6f861454c283cab7fef581bd2f2d57c5
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_6f861454c283cab7fef581bd2f2d57c5))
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
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(57,26-57,46); use=FStar.Int.fsti(57,26-57,46)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.fsti(57,33-57,36)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.fsti(57,39-57,44)
      (= (Prims.op_Modulus @x1 (BoxInt 2)) (BoxInt 0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
    :qid refinement_interpretation_Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
  :named refinement_interpretation_Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
; refinement kinding
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! (HasType Tm_refine_6f861454c283cab7fef581bd2f2d57c5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
; free var typing
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(57,4-57,17); use=FStar.Int.fsti(57,4-57,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
     (HasType (FStar.Int.op_At_Percent @x0 @x1) Prims.int))
    :pattern ((FStar.Int.op_At_Percent @x0 @x1))
    :qid typing_FStar.Int.op_At_Percent))
  :named typing_FStar.Int.op_At_Percent))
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n) (b: FStar.Int.int_t n).
;   (* - Could not prove post-condition *)
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: Prims.pos).
;           Prims.pow2 n == any_result ==>
;           (Prims.pow2 n > 0 ==> Prims.pow2 n > 0 /\ Prims.pow2 n % 2 = 0) /\
;           (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;               return_val == Prims.pow2 n ==>
;               Prims.pow2 n == return_val ==>
;               (forall (any_result: Prims.int).
;                   a + b @% Prims.pow2 n == any_result ==> FStar.Int.size (a + b @% Prims.pow2 n) n))
;       ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add_mod’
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
       (HasType @x1 (FStar.Int.int_t @x0))
       (HasType @x2 (FStar.Int.int_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(106,2-106,21)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.fsti(106,19-106,20)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(106,19-106,20)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(106,19-106,20)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(106,2-106,21)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=Prims.fst(670,14-670,15); use=FStar.Int.fsti(106,2-106,21)
           (= @x0 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(106,2-106,21)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.pos)
              ;; def=FStar.Int.fsti(57,26-106,21); use=FStar.Int.fsti(106,10-106,21)
              (= (Prims.pow2 @x0) @x4))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(106,2-106,21)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.Int.fsti(106,13-106,21)
               (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.fsti(106,13-106,21)
               (and
                ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.fsti(106,13-106,21)
                (or
                 label_2
                 ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.fsti(106,13-106,21)
                 (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0))))
                ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.fsti(106,13-106,21)
                (or
                 label_3
                 ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.fsti(106,13-106,21)
                 (= (Prims.op_Modulus (Prims.pow2 @x0) (BoxInt 2)) (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(106,2-106,21)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(106,2-106,21)
                  (= @x5 (Prims.pow2 @x0))
                  ;; def=FStar.Int.fsti(57,27-106,21); use=FStar.Int.fsti(106,2-106,21)
                  (= (Prims.pow2 @x0) @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(106,2-106,21)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.int)
                     ;; def=FStar.Int.fsti(105,51-106,21); use=FStar.Int.fsti(106,2-106,21)
                     (= (FStar.Int.op_At_Percent (Prims.op_Addition @x1 @x2) (Prims.pow2 @x0)) @x6))
                    ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(106,2-106,21)
                    (or
                     label_4
                     ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(106,2-106,21)
                     (Valid
                      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(106,2-106,21)
                      (FStar.Int.size
                       (FStar.Int.op_At_Percent (Prims.op_Addition @x1 @x2) (Prims.pow2 @x0))
                       @x0))))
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

; QUERY ID: (FStar.Int.add_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n) (b: FStar.Int.int_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.Int.int_t n)).
;     FStar.Int.size (a - b) n /\ (forall (pure_result: FStar.Int.int_t n). p pure_result) ==>
;     FStar.Int.size (a - b) n /\
;     (forall (return_val: FStar.Int.int_t n). return_val == a - b ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sub’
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
       (HasType @x1 (FStar.Int.int_t @x0))
       (HasType @x2 (FStar.Int.int_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero (FStar.Int.int_t @x0)))
          ;; def=FStar.Int.fsti(111,16-111,32); use=FStar.Int.fsti(113,4-113,9)
          (Valid
           ;; def=FStar.Int.fsti(111,16-111,32); use=FStar.Int.fsti(113,4-113,9)
           (FStar.Int.size (Prims.op_Subtraction @x1 @x2) @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fsti(113,4-113,9)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 (FStar.Int.int_t @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(113,4-113,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(113,4-113,9)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(113,4-113,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(113,4-113,9)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(113,4-113,9)
         (and
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(113,4-113,9)
          (or
           label_2
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(113,4-113,9)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(113,4-113,9)
            (FStar.Int.size (Prims.op_Subtraction @x1 @x2) @x0)))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(113,4-113,9)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.Int.int_t @x0))
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(113,4-113,9)
              (= @x4 (Prims.op_Subtraction @x1 @x2)))
             ;; def=Prims.fst(322,46-322,58); use=FStar.Int.fsti(113,4-113,9)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=FStar.Int.fsti(113,4-113,9)
              (ApplyTT @x3 @x4)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.sub, 1)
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

; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n) (b: FStar.Int.int_t n).
;   (* - Could not prove post-condition *)
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: Prims.pos).
;           Prims.pow2 n == any_result ==>
;           (Prims.pow2 n > 0 ==> Prims.pow2 n > 0 /\ Prims.pow2 n % 2 = 0) /\
;           (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;               return_val == Prims.pow2 n ==>
;               Prims.pow2 n == return_val ==>
;               (forall (any_result: Prims.int).
;                   a - b @% Prims.pow2 n == any_result ==> FStar.Int.size (a - b @% Prims.pow2 n) n))
;       ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sub_mod’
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
       (HasType @x1 (FStar.Int.int_t @x0))
       (HasType @x2 (FStar.Int.int_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(116,2-116,21)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.fsti(116,19-116,20)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(116,19-116,20)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(116,19-116,20)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(116,2-116,21)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=Prims.fst(670,14-670,15); use=FStar.Int.fsti(116,2-116,21)
           (= @x0 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(116,2-116,21)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.pos)
              ;; def=FStar.Int.fsti(57,26-116,21); use=FStar.Int.fsti(116,10-116,21)
              (= (Prims.pow2 @x0) @x4))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(116,2-116,21)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.Int.fsti(116,13-116,21)
               (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.fsti(116,13-116,21)
               (and
                ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.fsti(116,13-116,21)
                (or
                 label_2
                 ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.fsti(116,13-116,21)
                 (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0))))
                ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.fsti(116,13-116,21)
                (or
                 label_3
                 ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.fsti(116,13-116,21)
                 (= (Prims.op_Modulus (Prims.pow2 @x0) (BoxInt 2)) (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(116,2-116,21)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(116,2-116,21)
                  (= @x5 (Prims.pow2 @x0))
                  ;; def=FStar.Int.fsti(57,27-116,21); use=FStar.Int.fsti(116,2-116,21)
                  (= (Prims.pow2 @x0) @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(116,2-116,21)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.int)
                     ;; def=FStar.Int.fsti(115,51-116,21); use=FStar.Int.fsti(116,2-116,21)
                     (=
                      (FStar.Int.op_At_Percent (Prims.op_Subtraction @x1 @x2) (Prims.pow2 @x0))
                      @x6))
                    ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(116,2-116,21)
                    (or
                     label_4
                     ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(116,2-116,21)
                     (Valid
                      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(116,2-116,21)
                      (FStar.Int.size
                       (FStar.Int.op_At_Percent (Prims.op_Subtraction @x1 @x2) (Prims.pow2 @x0))
                       @x0))))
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

; QUERY ID: (FStar.Int.sub_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n) (b: FStar.Int.int_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.Int.int_t n)).
;     FStar.Int.size (a * b) n /\ (forall (pure_result: FStar.Int.int_t n). p pure_result) ==>
;     FStar.Int.size (a * b) n /\
;     (forall (return_val: FStar.Int.int_t n). return_val == a * b ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul’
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
       (HasType @x1 (FStar.Int.int_t @x0))
       (HasType @x2 (FStar.Int.int_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero (FStar.Int.int_t @x0)))
          ;; def=FStar.Int.fsti(121,16-121,32); use=FStar.Int.fsti(123,4-123,9)
          (Valid
           ;; def=FStar.Int.fsti(121,16-121,32); use=FStar.Int.fsti(123,4-123,9)
           (FStar.Int.size (Prims.op_Star @x1 @x2) @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fsti(123,4-123,9)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 (FStar.Int.int_t @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(123,4-123,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(123,4-123,9)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(123,4-123,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(123,4-123,9)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(123,4-123,9)
         (and
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(123,4-123,9)
          (or
           label_2
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(123,4-123,9)
           (Valid
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(123,4-123,9)
            (FStar.Int.size (Prims.op_Star @x1 @x2) @x0)))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(123,4-123,9)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.Int.int_t @x0))
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(123,4-123,9)
              (= @x4 (Prims.op_Star @x1 @x2)))
             ;; def=Prims.fst(322,46-322,58); use=FStar.Int.fsti(123,4-123,9)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=FStar.Int.fsti(123,4-123,9)
              (ApplyTT @x3 @x4)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int.mul, 1)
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

; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n) (b: FStar.Int.int_t n).
;   (* - Could not prove post-condition *)
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: Prims.pos).
;           Prims.pow2 n == any_result ==>
;           (Prims.pow2 n > 0 ==> Prims.pow2 n > 0 /\ Prims.pow2 n % 2 = 0) /\
;           (forall (return_val: p: Prims.int{p > 0 /\ p % 2 = 0}).
;               return_val == Prims.pow2 n ==>
;               Prims.pow2 n == return_val ==>
;               (forall (any_result: Prims.int).
;                   a * b @% Prims.pow2 n == any_result ==> FStar.Int.size (a * b @% Prims.pow2 n) n))
;       ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul_mod’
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
       (HasType @x1 (FStar.Int.int_t @x0))
       (HasType @x2 (FStar.Int.int_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(126,2-126,21)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Int.fsti(126,19-126,20)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(126,19-126,20)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Int.fsti(126,19-126,20)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(126,2-126,21)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=Prims.fst(670,14-670,15); use=FStar.Int.fsti(126,2-126,21)
           (= @x0 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(126,2-126,21)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.pos)
              ;; def=FStar.Int.fsti(57,26-126,21); use=FStar.Int.fsti(126,10-126,21)
              (= (Prims.pow2 @x0) @x4))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(126,2-126,21)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.Int.fsti(126,13-126,21)
               (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=FStar.Int.fsti(57,33-57,44); use=FStar.Int.fsti(126,13-126,21)
               (and
                ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.fsti(126,13-126,21)
                (or
                 label_2
                 ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.fsti(126,13-126,21)
                 (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0))))
                ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.fsti(126,13-126,21)
                (or
                 label_3
                 ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.fsti(126,13-126,21)
                 (= (Prims.op_Modulus (Prims.pow2 @x0) (BoxInt 2)) (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(126,2-126,21)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(126,2-126,21)
                  (= @x5 (Prims.pow2 @x0))
                  ;; def=FStar.Int.fsti(57,27-126,21); use=FStar.Int.fsti(126,2-126,21)
                  (= (Prims.pow2 @x0) @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(126,2-126,21)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.int)
                     ;; def=FStar.Int.fsti(125,51-126,21); use=FStar.Int.fsti(126,2-126,21)
                     (= (FStar.Int.op_At_Percent (Prims.op_Star @x1 @x2) (Prims.pow2 @x0)) @x6))
                    ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(126,2-126,21)
                    (or
                     label_4
                     ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(126,2-126,21)
                     (Valid
                      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(126,2-126,21)
                      (FStar.Int.size
                       (FStar.Int.op_At_Percent (Prims.op_Star @x1 @x2) (Prims.pow2 @x0))
                       @x0))))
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

; QUERY ID: (FStar.Int.mul_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.op_Slash_Subtraction (Term Term) Term)
; Equation for FStar.Int.op_Slash_Subtraction
;;; Fact-ids: Name FStar.Int.op_Slash_Subtraction; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(52,4-52,24); use=FStar.Int.fsti(52,4-52,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.op_Slash_Subtraction @x0 @x1)
     (let
       ((@lb2
         (Prims.op_BarBar
          (Prims.op_AmpAmp
           (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))
           (Prims.op_LessThan @x1 (BoxInt 0)))
          (Prims.op_AmpAmp
           (Prims.op_LessThan @x0 (BoxInt 0))
           (Prims.op_GreaterThanOrEqual @x1 (BoxInt 0))))))
      (ite
       (= @lb2 (BoxBool true))
       (Prims.op_Minus (Prims.op_Division (Prims.abs @x0) (Prims.abs @x1)))
       (Prims.op_Division (Prims.abs @x0) (Prims.abs @x1)))))
    :pattern ((FStar.Int.op_Slash_Subtraction @x0 @x1))
    :qid equation_FStar.Int.op_Slash_Subtraction))
  :named equation_FStar.Int.op_Slash_Subtraction))
; free var typing
;;; Fact-ids: Name FStar.Int.op_Slash_Subtraction; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(52,4-52,24); use=FStar.Int.fsti(52,4-52,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
     (HasType (FStar.Int.op_Slash_Subtraction @x0 @x1) Prims.int))
    :pattern ((FStar.Int.op_Slash_Subtraction @x0 @x1))
    :qid typing_FStar.Int.op_Slash_Subtraction))
  :named typing_FStar.Int.op_Slash_Subtraction))
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(131,29-131,48); use=FStar.Int.fsti(131,29-131,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
  :named refinement_kinding_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(131,29-131,48); use=FStar.Int.fsti(131,29-131,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int.int_t @x2))
      ;; def=FStar.Int.fsti(131,40-131,46); use=FStar.Int.fsti(131,40-131,46)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x2)))
    :qid refinement_interpretation_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
  :named refinement_interpretation_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
; haseq for Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(131,29-131,48); use=FStar.Int.fsti(131,29-131,48)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int.int_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0))))
    :qid haseqTm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
  :named haseqTm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))

(declare-fun Tm_refine_06edf62b91e8bf956f0b265ef1606669 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int.fsti(135,2-135,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_06edf62b91e8bf956f0b265ef1606669 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_06edf62b91e8bf956f0b265ef1606669 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_06edf62b91e8bf956f0b265ef1606669))
  :named refinement_kinding_Tm_refine_06edf62b91e8bf956f0b265ef1606669))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int.fsti(135,2-135,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_06edf62b91e8bf956f0b265ef1606669 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int.int_t @x4))
      ;; def=FStar.Int.fsti(133,16-133,33); use=FStar.Int.fsti(135,2-135,8)
      (Valid
       ;; def=FStar.Int.fsti(133,16-133,33); use=FStar.Int.fsti(135,2-135,8)
       (FStar.Int.size (FStar.Int.op_Slash_Subtraction @x2 @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_06edf62b91e8bf956f0b265ef1606669 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_06edf62b91e8bf956f0b265ef1606669))
  :named refinement_interpretation_Tm_refine_06edf62b91e8bf956f0b265ef1606669))
; haseq for Tm_refine_06edf62b91e8bf956f0b265ef1606669
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int.fsti(135,2-135,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_06edf62b91e8bf956f0b265ef1606669 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.Int.int_t @x2))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_06edf62b91e8bf956f0b265ef1606669 @x0 @x1 @x2))))
    :qid haseqTm_refine_06edf62b91e8bf956f0b265ef1606669))
  :named haseqTm_refine_06edf62b91e8bf956f0b265ef1606669))

; Encoding query formula : forall (n: Prims.pos) (a: FStar.Int.int_t n) (b: FStar.Int.int_t n {b <> 0}).
;   (FStar.Int.size b n /\ b <> 0 ==> b <> 0) /\
;   (forall (any_result: b: FStar.Int.int_t n {b <> 0}).
;       b == any_result ==>
;       (forall (any_result: Prims.int).
;           a /- b == any_result ==>
;           (forall (any_result: Prims.prop).
;               FStar.Int.size (a /- b) n == any_result ==>
;               (forall (_: FStar.Int.int_t n).
;                   (* - Subtyping check failed\n  - Expected type b: Prims.int{b <> 0} got type b: int_t n {b <> 0} *)
;                   FStar.Int.size b n /\ b <> 0 ==> b <> 0) /\
;               (forall (c: _: FStar.Int.int_t n {FStar.Int.size (a /- b) n}).
;                   (* - Could not prove post-condition *)
;                   b <> 0 ==> FStar.Int.size b n /\ b <> 0 ==> b <> 0)))) /\
;   (forall (p: Prims.pure_post (FStar.Int.int_t n)).
;       FStar.Int.size (a /- b) n /\
;       (forall (pure_result: FStar.Int.int_t n). (b <> 0 ==> a /- b = pure_result) ==> p pure_result) ==>
;       (FStar.Int.size b n /\ b <> 0 ==> b <> 0) /\
;       (forall (any_result: b: FStar.Int.int_t n {b <> 0}).
;           b == any_result ==>
;           (forall (any_result: Prims.int).
;               a /- b == any_result ==>
;               FStar.Int.size (a /- b) n /\
;               (forall (return_val: FStar.Int.int_t n).
;                   return_val == a /- b ==>
;                   return_val == a /- b ==>
;                   (forall (return_val: FStar.Int.int_t n). return_val == return_val ==> p return_val
;                   )))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div’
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
       (HasType @x1 (FStar.Int.int_t @x0))
       (HasType @x2 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0)))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       (implies
        ;; def=FStar.Int.fsti(47,27-131,46); use=FStar.Int.fsti(135,2-135,8)
        (and
         ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(135,2-135,8)
         (Valid
          ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(135,2-135,8)
          (FStar.Int.size @x2 @x0))
         ;; def=FStar.Int.fsti(131,40-131,46); use=FStar.Int.fsti(135,2-135,8)
         (not (= @x2 (BoxInt 0))))
        ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(133,28-133,29)
        (or
         label_1
         ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(135,2-135,8)
         (not (= @x2 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(135,2-135,8)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0))
           ;; def=FStar.Int.fsti(52,34-131,31); use=FStar.Int.fsti(135,2-135,8)
           (= @x2 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(135,2-135,8)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.Int.fsti(44,10-133,30); use=FStar.Int.fsti(135,2-135,8)
              (= (FStar.Int.op_Slash_Subtraction @x1 @x2) @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(135,2-135,8)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.prop)
                 ;; def=Prims.fst(407,23-407,26); use=FStar.Int.fsti(135,2-135,8)
                 (= (FStar.Int.size (FStar.Int.op_Slash_Subtraction @x1 @x2) @x0) @x5))
                ;; def=FStar.Int.fsti(135,2-135,8); use=FStar.Int.fsti(135,2-135,8)
                (and
                 ;; def=FStar.Int.fsti(134,25-134,46); use=FStar.Int.fsti(135,2-135,8)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (FStar.Int.int_t @x0))
                     ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(135,2-135,8)
                     (Valid
                      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(135,2-135,8)
                      (FStar.Int.size @x2 @x0))
                     ;; def=FStar.Int.fsti(131,40-131,46); use=FStar.Int.fsti(135,2-135,8)
                     (not (= @x2 (BoxInt 0))))
                    ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(133,28-133,29)
                    (or
                     label_2
                     ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(135,2-135,8)
                     (not (= @x2 (BoxInt 0)))))
                   :qid @query.4))
                 ;; def=FStar.Int.fsti(135,2-135,8); use=FStar.Int.fsti(135,2-135,8)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (Tm_refine_06edf62b91e8bf956f0b265ef1606669 @x1 @x2 @x0))
                     ;; def=FStar.Int.fsti(134,25-134,31); use=FStar.Int.fsti(135,2-135,8)
                     (not (= @x2 (BoxInt 0)))
                     ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(135,2-135,8)
                     (Valid
                      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(135,2-135,8)
                      (FStar.Int.size @x2 @x0))
                     ;; def=FStar.Int.fsti(131,40-131,46); use=FStar.Int.fsti(135,2-135,8)
                     (not (= @x2 (BoxInt 0))))
                    ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(134,41-134,42)
                    (or
                     label_3
                     ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(135,2-135,8)
                     (not (= @x2 (BoxInt 0)))))
                   :qid @query.5))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero (FStar.Int.int_t @x0)))
           ;; def=FStar.Int.fsti(133,16-133,33); use=FStar.Int.fsti(135,2-135,8)
           (Valid
            ;; def=FStar.Int.fsti(133,16-133,33); use=FStar.Int.fsti(135,2-135,8)
            (FStar.Int.size (FStar.Int.op_Slash_Subtraction @x1 @x2) @x0))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Int.fsti(135,2-135,8)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_4 (HasType @x4 (FStar.Int.int_t @x0)))
               (implies
                ;; def=FStar.Int.fsti(134,25-134,31); use=FStar.Int.fsti(135,2-135,8)
                (not (= @x2 (BoxInt 0)))
                ;; def=FStar.Int.fsti(134,36-134,46); use=FStar.Int.fsti(135,2-135,8)
                (or
                 label_5
                 ;; def=FStar.Int.fsti(134,36-134,46); use=FStar.Int.fsti(135,2-135,8)
                 (= (FStar.Int.op_Slash_Subtraction @x1 @x2) @x4))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(135,2-135,8)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(135,2-135,8)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(135,2-135,8)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Int.fsti(135,2-135,8)
                (ApplyTT @x3 @x4)))
             :qid @query.7)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(135,2-135,8)
          (and
           (implies
            ;; def=FStar.Int.fsti(47,27-131,46); use=FStar.Int.fsti(135,7-135,8)
            (and
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(135,7-135,8)
             (Valid
              ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(135,7-135,8)
              (FStar.Int.size @x2 @x0))
             ;; def=FStar.Int.fsti(131,40-131,46); use=FStar.Int.fsti(135,7-135,8)
             (not (= @x2 (BoxInt 0))))
            ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(135,7-135,8)
            (or
             label_6
             ;; def=FStar.Int.fsti(52,40-52,46); use=FStar.Int.fsti(135,7-135,8)
             (not (= @x2 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(135,2-135,8)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0))
               ;; def=FStar.Int.fsti(52,34-131,31); use=FStar.Int.fsti(135,2-135,8)
               (= @x2 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Int.fsti(135,2-135,8)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.int)
                  ;; def=FStar.Int.fsti(132,11-135,8); use=FStar.Int.fsti(135,2-135,8)
                  (= (FStar.Int.op_Slash_Subtraction @x1 @x2) @x5))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Int.fsti(135,2-135,8)
                 (and
                  ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(135,2-135,8)
                  (or
                   label_7
                   ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(135,2-135,8)
                   (Valid
                    ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(135,2-135,8)
                    (FStar.Int.size (FStar.Int.op_Slash_Subtraction @x1 @x2) @x0)))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.Int.fsti(135,2-135,8)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (FStar.Int.int_t @x0))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.Int.fsti(135,2-135,8)
                      (= @x6 (FStar.Int.op_Slash_Subtraction @x1 @x2))
                      ;; def=FStar.Int.fsti(132,11-135,8); use=FStar.Int.fsti(135,2-135,8)
                      (= @x6 (FStar.Int.op_Slash_Subtraction @x1 @x2)))
                     ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (FStar.Int.int_t @x0))
                         ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                         (= @x7 @x6))
                        ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                        (Valid
                         ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                         (ApplyTT @x3 @x7)))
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

; QUERY ID: (FStar.Int.div, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 (Term) Term)
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
; haseq for Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9
;;; Fact-ids: Name FStar.Int.div; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(131,29-131,48); use=FStar.Int.fsti(131,29-131,48)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int.int_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0))))
    :qid haseqTm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
  :named haseqTm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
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
;;; Fact-ids: Name FStar.Int.div; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(131,29-131,48); use=FStar.Int.fsti(131,29-131,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int.int_t @x2))
      ;; def=FStar.Int.fsti(131,40-131,46); use=FStar.Int.fsti(131,40-131,46)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x2)))
    :qid refinement_interpretation_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
  :named refinement_interpretation_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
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
;;; Fact-ids: Name FStar.Int.div; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(131,29-131,48); use=FStar.Int.fsti(131,29-131,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
  :named refinement_kinding_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
; free var typing
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(137,24-137,48); use=FStar.Int.fsti(137,24-137,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
  :named refinement_kinding_Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(137,24-137,48); use=FStar.Int.fsti(137,24-137,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int.int_t @x2))
      ;; def=FStar.Int.fsti(137,34-137,47); use=FStar.Int.fsti(137,34-137,47)
      (< (BoxInt_proj_0 (FStar.Int.min_int @x2)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x2)))
    :qid refinement_interpretation_Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
  :named refinement_interpretation_Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
; haseq for Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(137,24-137,48); use=FStar.Int.fsti(137,24-137,48)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int.int_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0))))
    :qid haseqTm_refine_8506aeb4dd19f2072121aa1df21f1bb2))
  :named haseqTm_refine_8506aeb4dd19f2072121aa1df21f1bb2))

; Encoding query formula : forall (n: Prims.pos)
;   (a: FStar.Int.int_t n {FStar.Int.min_int n < a})
;   (b: FStar.Int.int_t n {b <> 0})
;   (_: Prims.squash (FStar.Int.size a n)).
;   (* - Could not prove post-condition *) FStar.Int.size b n /\ b <> 0 ==> b <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int.div_size’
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
   ;; def=FStar.Int.fsti(137,0-138,56); use=FStar.Int.fsti(137,0-138,56)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 (Tm_refine_8506aeb4dd19f2072121aa1df21f1bb2 @x0))
       (HasType @x2 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0))
       (HasType @x3 (Prims.squash (FStar.Int.size @x1 @x0)))
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(138,50-138,51)
       (Valid
        ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(138,50-138,51)
        (FStar.Int.size @x2 @x0))
       ;; def=FStar.Int.fsti(137,62-137,68); use=FStar.Int.fsti(138,50-138,51)
       (not (= @x2 (BoxInt 0))))
      ;; def=Prims.fst(648,22-648,28); use=FStar.Int.fsti(138,50-138,51)
      (or
       label_1
       ;; def=Prims.fst(648,22-648,28); use=FStar.Int.fsti(138,50-138,51)
       (not (= @x2 (BoxInt 0)))))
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

; QUERY ID: (FStar.Int.div_size, 1)
; STATUS: unsat
