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
;           | 128 -> Prims.pow2 x = 0x100000000000000000000000000000000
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
;                         (x == 128 ==>
;                           (forall (pure_result: Prims.unit).
;                               Prims.pow2 128 = 0x100000000000000000000000000000000 ==> k pure_result
;                           )) /\
;                         (~(x = 128) ==>
;                           (forall (b: Prims.int).
;                               x == b ==> (forall (any_result: Prims.unit). k any_result))))))))))))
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(25,3-35,13)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              (let ((@lb3 @x0))
               (ite
                (= @lb3 (BoxInt 0))
                ;; def=FStar.UInt.fsti(27,11-27,14); use=FStar.UInt.fst(25,3-35,13)
                (or
                 label_2
                 ;; def=FStar.UInt.fsti(27,11-27,14); use=FStar.UInt.fst(25,3-35,13)
                 (= (Prims.pow2 @x0) (BoxInt 1)))
                (ite
                 (= @lb3 (BoxInt 1))
                 ;; def=FStar.UInt.fsti(28,11-28,14); use=FStar.UInt.fst(25,3-35,13)
                 (or
                  label_3
                  ;; def=FStar.UInt.fsti(28,11-28,14); use=FStar.UInt.fst(25,3-35,13)
                  (= (Prims.pow2 @x0) (BoxInt 2)))
                 (ite
                  (= @lb3 (BoxInt 8))
                  ;; def=FStar.UInt.fsti(29,11-29,16); use=FStar.UInt.fst(25,3-35,13)
                  (or
                   label_4
                   ;; def=FStar.UInt.fsti(29,11-29,16); use=FStar.UInt.fst(25,3-35,13)
                   (= (Prims.pow2 @x0) (BoxInt 256)))
                  (ite
                   (= @lb3 (BoxInt 16))
                   ;; def=FStar.UInt.fsti(30,11-30,18); use=FStar.UInt.fst(25,3-35,13)
                   (or
                    label_5
                    ;; def=FStar.UInt.fsti(30,11-30,18); use=FStar.UInt.fst(25,3-35,13)
                    (= (Prims.pow2 @x0) (BoxInt 65536)))
                   (ite
                    (= @lb3 (BoxInt 31))
                    ;; def=FStar.UInt.fsti(31,11-31,23); use=FStar.UInt.fst(25,3-35,13)
                    (or
                     label_6
                     ;; def=FStar.UInt.fsti(31,11-31,23); use=FStar.UInt.fst(25,3-35,13)
                     (= (Prims.pow2 @x0) (BoxInt 2147483648)))
                    (ite
                     (= @lb3 (BoxInt 32))
                     ;; def=FStar.UInt.fsti(32,11-32,23); use=FStar.UInt.fst(25,3-35,13)
                     (or
                      label_7
                      ;; def=FStar.UInt.fsti(32,11-32,23); use=FStar.UInt.fst(25,3-35,13)
                      (= (Prims.pow2 @x0) (BoxInt 4294967296)))
                     (ite
                      (= @lb3 (BoxInt 63))
                      ;; def=FStar.UInt.fsti(33,11-33,32); use=FStar.UInt.fst(25,3-35,13)
                      (or
                       label_8
                       ;; def=FStar.UInt.fsti(33,11-33,32); use=FStar.UInt.fst(25,3-35,13)
                       (= (Prims.pow2 @x0) (BoxInt 9223372036854775808)))
                      (ite
                       (= @lb3 (BoxInt 64))
                       ;; def=FStar.UInt.fsti(34,11-34,33); use=FStar.UInt.fst(25,3-35,13)
                       (or
                        label_9
                        ;; def=FStar.UInt.fsti(34,11-34,33); use=FStar.UInt.fst(25,3-35,13)
                        (= (Prims.pow2 @x0) (BoxInt 18446744073709551616)))
                       (implies
                        (= @lb3 (BoxInt 128))
                        ;; def=FStar.UInt.fsti(35,12-35,49); use=FStar.UInt.fst(25,3-35,13)
                        (or
                         label_10
                         ;; def=FStar.UInt.fsti(35,12-35,49); use=FStar.UInt.fst(25,3-35,13)
                         (= (Prims.pow2 @x0) (BoxInt 340282366920938463463374607431768211456))))))))))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(25,3-35,13)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(25,3-35,13)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(25,3-35,13)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(25,3-35,13)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(25,3-35,13)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(25,3-35,13)
             (forall ((@x3 Term))
              (! (implies
                ;; def=Prims.fst(368,75-368,81); use=FStar.UInt.fst(25,3-35,13)
                (Valid
                 ;; def=Prims.fst(368,75-368,81); use=FStar.UInt.fst(25,3-35,13)
                 (ApplyTT @x1 @x3))
                ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(25,3-35,13)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(25,3-35,13)
                 (ApplyTT @x2 @x3)))
               :weight 0
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(25,3-35,13)
            (and
             (implies
              ;; def=FStar.UInt.fst(24,16-26,6); use=FStar.UInt.fst(25,9-26,6)
              (= @x0 (BoxInt 0))
              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(26,11-26,22)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 Prims.unit)
                  ;; def=FStar.UInt.fst(26,23-26,36); use=FStar.UInt.fst(26,11-26,22)
                  (= (Prims.pow2 (BoxInt 0)) (BoxInt 1)))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(26,11-26,22)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(26,11-26,22)
                  (ApplyTT @x2 @x3)))
                :qid @query.5)))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(25,3-35,13)
              (not
               ;; def=FStar.UInt.fst(24,16-26,6); use=FStar.UInt.fst(25,9-26,6)
               (= @x0 (BoxInt 0)))
              ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(25,3-35,13)
              (and
               (implies
                ;; def=FStar.UInt.fst(24,16-27,6); use=FStar.UInt.fst(25,9-27,6)
                (= @x0 (BoxInt 1))
                ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(27,11-27,22)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Prims.unit)
                    ;; def=FStar.UInt.fst(27,23-27,36); use=FStar.UInt.fst(27,11-27,22)
                    (= (Prims.pow2 (BoxInt 1)) (BoxInt 2)))
                   ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(27,11-27,22)
                   (Valid
                    ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(27,11-27,22)
                    (ApplyTT @x2 @x3)))
                  :qid @query.6)))
               (implies
                ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(25,3-35,13)
                (not
                 ;; def=FStar.UInt.fst(24,16-27,6); use=FStar.UInt.fst(25,9-27,6)
                 (= @x0 (BoxInt 1)))
                ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(25,3-35,13)
                (and
                 (implies
                  ;; def=FStar.UInt.fst(24,16-28,6); use=FStar.UInt.fst(25,9-28,6)
                  (= @x0 (BoxInt 8))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(28,11-28,22)
                  (forall ((@x3 Term))
                   (! (implies
                     (and
                      (HasType @x3 Prims.unit)
                      ;; def=FStar.UInt.fst(28,23-28,38); use=FStar.UInt.fst(28,11-28,22)
                      (= (Prims.pow2 (BoxInt 8)) (BoxInt 256)))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(28,11-28,22)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(28,11-28,22)
                      (ApplyTT @x2 @x3)))
                    :qid @query.7)))
                 (implies
                  ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(25,3-35,13)
                  (not
                   ;; def=FStar.UInt.fst(24,16-28,6); use=FStar.UInt.fst(25,9-28,6)
                   (= @x0 (BoxInt 8)))
                  ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(25,3-35,13)
                  (and
                   (implies
                    ;; def=FStar.UInt.fst(24,16-29,7); use=FStar.UInt.fst(25,9-29,7)
                    (= @x0 (BoxInt 16))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(29,11-29,22)
                    (forall ((@x3 Term))
                     (! (implies
                       (and
                        (HasType @x3 Prims.unit)
                        ;; def=FStar.UInt.fst(29,23-29,41); use=FStar.UInt.fst(29,11-29,22)
                        (= (Prims.pow2 (BoxInt 16)) (BoxInt 65536)))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(29,11-29,22)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(29,11-29,22)
                        (ApplyTT @x2 @x3)))
                      :qid @query.8)))
                   (implies
                    ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(25,3-35,13)
                    (not
                     ;; def=FStar.UInt.fst(24,16-29,7); use=FStar.UInt.fst(25,9-29,7)
                     (= @x0 (BoxInt 16)))
                    ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(25,3-35,13)
                    (and
                     (implies
                      ;; def=FStar.UInt.fst(24,16-30,7); use=FStar.UInt.fst(25,9-30,7)
                      (= @x0 (BoxInt 31))
                      ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(30,11-30,22)
                      (forall ((@x3 Term))
                       (! (implies
                         (and
                          (HasType @x3 Prims.unit)
                          ;; def=FStar.UInt.fst(30,23-30,46); use=FStar.UInt.fst(30,11-30,22)
                          (= (Prims.pow2 (BoxInt 31)) (BoxInt 2147483648)))
                         ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(30,11-30,22)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(30,11-30,22)
                          (ApplyTT @x2 @x3)))
                        :qid @query.9)))
                     (implies
                      ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(25,3-35,13)
                      (not
                       ;; def=FStar.UInt.fst(24,16-30,7); use=FStar.UInt.fst(25,9-30,7)
                       (= @x0 (BoxInt 31)))
                      ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(25,3-35,13)
                      (and
                       (implies
                        ;; def=FStar.UInt.fst(24,16-31,7); use=FStar.UInt.fst(25,9-31,7)
                        (= @x0 (BoxInt 32))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(31,11-31,22)
                        (forall ((@x3 Term))
                         (! (implies
                           (and
                            (HasType @x3 Prims.unit)
                            ;; def=FStar.UInt.fst(31,23-31,46); use=FStar.UInt.fst(31,11-31,22)
                            (= (Prims.pow2 (BoxInt 32)) (BoxInt 4294967296)))
                           ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(31,11-31,22)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(31,11-31,22)
                            (ApplyTT @x2 @x3)))
                          :qid @query.10)))
                       (implies
                        ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(25,3-35,13)
                        (not
                         ;; def=FStar.UInt.fst(24,16-31,7); use=FStar.UInt.fst(25,9-31,7)
                         (= @x0 (BoxInt 32)))
                        ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(25,3-35,13)
                        (and
                         (implies
                          ;; def=FStar.UInt.fst(24,16-32,7); use=FStar.UInt.fst(25,9-32,7)
                          (= @x0 (BoxInt 63))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(32,11-32,22)
                          (forall ((@x3 Term))
                           (! (implies
                             (and
                              (HasType @x3 Prims.unit)
                              ;; def=FStar.UInt.fst(32,23-32,55); use=FStar.UInt.fst(32,11-32,22)
                              (= (Prims.pow2 (BoxInt 63)) (BoxInt 9223372036854775808)))
                             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(32,11-32,22)
                             (Valid
                              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(32,11-32,22)
                              (ApplyTT @x2 @x3)))
                            :qid @query.11)))
                         (implies
                          ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(25,3-35,13)
                          (not
                           ;; def=FStar.UInt.fst(24,16-32,7); use=FStar.UInt.fst(25,9-32,7)
                           (= @x0 (BoxInt 63)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(25,3-35,13)
                          (and
                           (implies
                            ;; def=FStar.UInt.fst(24,16-33,7); use=FStar.UInt.fst(25,9-33,7)
                            (= @x0 (BoxInt 64))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(33,11-33,22)
                            (forall ((@x3 Term))
                             (! (implies
                               (and
                                (HasType @x3 Prims.unit)
                                ;; def=FStar.UInt.fst(33,23-33,56); use=FStar.UInt.fst(33,11-33,22)
                                (= (Prims.pow2 (BoxInt 64)) (BoxInt 18446744073709551616)))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(33,11-33,22)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(33,11-33,22)
                                (ApplyTT @x2 @x3)))
                              :qid @query.12)))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(25,3-35,13)
                            (not
                             ;; def=FStar.UInt.fst(24,16-33,7); use=FStar.UInt.fst(25,9-33,7)
                             (= @x0 (BoxInt 64)))
                            ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(25,3-35,13)
                            (and
                             (implies
                              ;; def=FStar.UInt.fst(24,16-34,8); use=FStar.UInt.fst(25,9-34,8)
                              (= @x0 (BoxInt 128))
                              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(34,12-34,23)
                              (forall ((@x3 Term))
                               (! (implies
                                 (and
                                  (HasType @x3 Prims.unit)
                                  ;; def=FStar.UInt.fst(34,24-34,72); use=FStar.UInt.fst(34,12-34,23)
                                  (=
                                   (Prims.pow2 (BoxInt 128))
                                   (BoxInt 340282366920938463463374607431768211456)))
                                 ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(34,12-34,23)
                                 (Valid
                                  ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(34,12-34,23)
                                  (ApplyTT @x2 @x3)))
                                :qid @query.13)))
                             (implies
                              ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(25,3-35,13)
                              (not
                               ;; def=FStar.UInt.fst(24,16-34,8); use=FStar.UInt.fst(25,9-34,8)
                               (= @x0 (BoxInt 128)))
                              ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fst(25,3-35,13)
                              (forall ((@x3 Term))
                               (! (implies
                                 (and
                                  (HasType @x3 Prims.int)
                                  ;; def=FStar.UInt.fst(24,16-35,6); use=FStar.UInt.fst(25,9-35,6)
                                  (= @x0 @x3))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(25,3-35,13)
                                 (forall ((@x4 Term))
                                  (! (implies
                                    (HasType @x4 Prims.unit)
                                    ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(25,3-35,13)
                                    (Valid
                                     ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(25,3-35,13)
                                     (ApplyTT @x2 @x4)))
                                   :qid @query.15)))
                                :qid @query.14)))))))))))))))))))))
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

; QUERY ID: (FStar.UInt.pow2_values, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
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
; Equation for FStar.UInt.fits
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt.fits @x0 @x1)
     (Prims.op_AmpAmp
      (Prims.op_LessThanOrEqual (FStar.UInt.min_int @x1) @x0)
      (Prims.op_LessThanOrEqual @x0 (FStar.UInt.max_int @x1))))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid equation_FStar.UInt.fits))
  :named equation_FStar.UInt.fits))
; Equation for FStar.UInt.max_int
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.max_int @x0) (Prims.op_Subtraction (Prims.pow2 @x0) (BoxInt 1)))
    :pattern ((FStar.UInt.max_int @x0))
    :qid equation_FStar.UInt.max_int))
  :named equation_FStar.UInt.max_int))
; Equation for FStar.UInt.min_int
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.min_int @x0) (BoxInt 0))
    :pattern ((FStar.UInt.min_int @x0))
    :qid equation_FStar.UInt.min_int))
  :named equation_FStar.UInt.min_int))
; Equation for FStar.UInt.size
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.size @x0 @x1) (Prims.b2t (FStar.UInt.fits @x0 @x1)))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid equation_FStar.UInt.size))
  :named equation_FStar.UInt.size))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; Lemma: FStar.UInt.pow2_values
;;; Fact-ids: Name FStar.UInt.pow2_values; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.UInt.fsti(27,11-27,14); use=FStar.UInt.fst(24,4-24,15)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.UInt.fsti(28,11-28,14); use=FStar.UInt.fst(24,4-24,15)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.UInt.fsti(29,11-29,16); use=FStar.UInt.fst(24,4-24,15)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.UInt.fsti(30,11-30,18); use=FStar.UInt.fst(24,4-24,15)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.UInt.fsti(31,11-31,23); use=FStar.UInt.fst(24,4-24,15)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.UInt.fsti(32,11-32,23); use=FStar.UInt.fst(24,4-24,15)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.UInt.fsti(33,11-33,32); use=FStar.UInt.fst(24,4-24,15)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (ite
              (= @lb1 (BoxInt 64))
              ;; def=FStar.UInt.fsti(34,11-34,33); use=FStar.UInt.fst(24,4-24,15)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))
              (implies
               (= @lb1 (BoxInt 128))
               ;; def=FStar.UInt.fsti(35,12-35,49); use=FStar.UInt.fst(24,4-24,15)
               (=
                (Prims.pow2.fuel_instrumented ZFuel @x0)
                (BoxInt 340282366920938463463374607431768211456)))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.UInt.pow2_values))
  :named lemma_FStar.UInt.pow2_values))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
; free var typing
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.fits @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid typing_FStar.UInt.fits))
  :named typing_FStar.UInt.fits))
; free var typing
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.max_int @x0) Prims.int))
    :pattern ((FStar.UInt.max_int @x0))
    :qid typing_FStar.UInt.max_int))
  :named typing_FStar.UInt.max_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.min_int @x0) Prims.int))
    :pattern ((FStar.UInt.min_int @x0))
    :qid typing_FStar.UInt.min_int))
  :named typing_FStar.UInt.min_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.size @x0 @x1) Prims.prop))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid typing_FStar.UInt.size))
  :named typing_FStar.UInt.size))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
; Encoding query formula : forall (n: Prims.nat). (* - Could not prove post-condition *) FStar.UInt.size 0 n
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
      (HasType @x0 Prims.nat)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(57,36-57,37)
      (or
       label_1
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(57,36-57,37)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(57,36-57,37)
        (FStar.UInt.size (BoxInt 0) @x0))))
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

; QUERY ID: (FStar.UInt.zero, 1)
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (p: Prims.nat{p < n}).
;   (n > 0 ==> n >= 0) /\
;   (n - 1 >= 0) /\
;   (forall (return_val: Prims.nat).
;       return_val == n - 1 ==>
;       p <= n - 1 /\
;       (forall (pure_result: Prims.unit).
;           Prims.pow2 p <= Prims.pow2 (n - 1) ==>
;           Prims.pow2 p > 0 ==> FStar.UInt.size (Prims.pow2 p) n))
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(59,49-60,34)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(60,2-60,34)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(59,49-59,50)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(60,2-60,34)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(60,17-60,24)
       (or
        label_2
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(60,17-60,24)
        (>= (BoxInt_proj_0 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(60,2-60,34)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.nat)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(60,2-60,34)
           (= @x2 (Prims.op_Subtraction @x0 (BoxInt 1))))
          ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fsti(60,2-60,16)
          (and
           ;; def=FStar.Math.Lemmas.fsti(151,12-151,20); use=FStar.UInt.fsti(60,2-60,16)
           (or
            label_3
            ;; def=FStar.Math.Lemmas.fsti(151,12-151,20); use=FStar.UInt.fsti(60,2-60,16)
            (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x0 (BoxInt 1)))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fsti(60,2-60,16)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.unit)
               ;; def=FStar.Math.Lemmas.fsti(152,12-152,30); use=FStar.UInt.fsti(60,2-60,16)
               (<=
                (BoxInt_proj_0 (Prims.pow2 @x1))
                (BoxInt_proj_0 (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1)))))
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(60,28-60,34)
               (> (BoxInt_proj_0 (Prims.pow2 @x1)) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(60,28-60,34)
              (or
               label_4
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(60,28-60,34)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(60,28-60,34)
                (FStar.UInt.size (Prims.pow2 @x1) @x0))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.pow2_n, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos). (n > 0 ==> n >= 0) /\ FStar.UInt.size 1 n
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
      (HasType @x0 Prims.pos)
      ;; def=FStar.UInt.fsti(62,9-62,36); use=FStar.UInt.fsti(62,30-62,36)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(62,35-62,36)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(62,30-62,31)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(62,35-62,36)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(62,35-62,36)
       (or
        label_2
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(62,35-62,36)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(62,35-62,36)
         (FStar.UInt.size (BoxInt 1) @x0)))))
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

; QUERY ID: (FStar.UInt.one, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat).
;   (* - Could not prove post-condition *) FStar.UInt.size (FStar.UInt.max_int n) n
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
      (HasType @x0 Prims.nat)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(64,36-64,45)
      (or
       label_1
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(64,36-64,45)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(64,36-64,45)
        (FStar.UInt.size (FStar.UInt.max_int @x0) @x0))))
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

; QUERY ID: (FStar.UInt.ones, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
; Equation for FStar.UInt.uint_t
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.uint_t @x0) (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid equation_FStar.UInt.uint_t))
  :named equation_FStar.UInt.uint_t))
; haseq for Tm_refine_f13070840248fced9d9d60d77bdae3ec
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))))
    :qid haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (Valid
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (FStar.UInt.size @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2)))
    :qid refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; free var typing
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.uint_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid typing_FStar.UInt.uint_t))
  :named typing_FStar.UInt.uint_t))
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
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.UInt.uint_t n)).
;     a < FStar.UInt.max_int n /\ (forall (pure_result: FStar.UInt.uint_t n). p pure_result) ==>
;     FStar.UInt.size (a + 1) n /\
;     (forall (return_val: FStar.UInt.uint_t n). return_val == a + 1 ==> p return_val)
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
      (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
          ;; def=FStar.UInt.fsti(68,12-68,33); use=FStar.UInt.fsti(69,4-69,9)
          (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.UInt.max_int @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fsti(69,4-69,9)
          (forall ((@x3 Term))
           (! (implies
             (or label_1 (HasType @x3 (FStar.UInt.uint_t @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(69,4-69,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(69,4-69,9)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(69,4-69,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(69,4-69,9)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(69,4-69,9)
         (and
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(69,4-69,9)
          (or
           label_2
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(69,4-69,9)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(69,4-69,9)
            (FStar.UInt.size (Prims.op_Addition @x1 (BoxInt 1)) @x0)))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(69,4-69,9)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt.uint_t @x0))
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(69,4-69,9)
              (= @x3 (Prims.op_Addition @x1 (BoxInt 1))))
             ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fsti(69,4-69,9)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fsti(69,4-69,9)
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

; QUERY ID: (FStar.UInt.incr, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.UInt.uint_t n)).
;     a > FStar.UInt.min_int n /\ (forall (pure_result: FStar.UInt.uint_t n). p pure_result) ==>
;     FStar.UInt.size (a - 1) n /\
;     (forall (return_val: FStar.UInt.uint_t n). return_val == a - 1 ==> p return_val)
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
      (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
          ;; def=FStar.UInt.fsti(72,12-72,33); use=FStar.UInt.fsti(73,4-73,9)
          (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.UInt.min_int @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fsti(73,4-73,9)
          (forall ((@x3 Term))
           (! (implies
             (or label_1 (HasType @x3 (FStar.UInt.uint_t @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(73,4-73,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(73,4-73,9)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(73,4-73,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(73,4-73,9)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(73,4-73,9)
         (and
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(73,4-73,9)
          (or
           label_2
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(73,4-73,9)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(73,4-73,9)
            (FStar.UInt.size (Prims.op_Subtraction @x1 (BoxInt 1)) @x0)))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(73,4-73,9)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.UInt.uint_t @x0))
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(73,4-73,9)
              (= @x3 (Prims.op_Subtraction @x1 (BoxInt 1))))
             ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fsti(73,4-73,9)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fsti(73,4-73,9)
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

; QUERY ID: (FStar.UInt.decr, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_LessThan (Term Term) Term)
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.UInt.uint_t n)).
;     a < FStar.UInt.max_int n /\
;     (forall (pure_result: FStar.UInt.uint_t n). a + 1 = pure_result ==> p pure_result) ==>
;     (forall (k: Prims.pure_post (FStar.UInt.uint_t n)).
;         (forall (x: FStar.UInt.uint_t n). {:pattern Prims.guard_free (k x)}
;             (x ==
;               (match a < FStar.UInt.max_int n with
;                 | true -> a + 1
;                 | _ -> 0) ==>
;               (forall (return_val: FStar.UInt.uint_t n). return_val == x ==> p return_val)) ==>
;             k x) ==>
;         (a < FStar.UInt.max_int n == true ==>
;           FStar.UInt.size (a + 1) n /\
;           (forall (return_val: FStar.UInt.uint_t n). return_val == a + 1 ==> k return_val)) /\
;         (~(a < FStar.UInt.max_int n = true) ==>
;           (forall (b: Prims.bool).
;               a < FStar.UInt.max_int n == b ==>
;               FStar.UInt.size 0 n /\ (forall (any_result: Prims.int). k any_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let incr_underspec’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
          ;; def=FStar.UInt.fsti(76,12-76,33); use=FStar.UInt.fst(38,2-38,36)
          (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.UInt.max_int @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(38,2-38,36)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 (FStar.UInt.uint_t @x0)))
              ;; def=FStar.UInt.fsti(77,21-77,30); use=FStar.UInt.fst(38,2-38,36)
              (or
               label_2
               ;; def=FStar.UInt.fsti(77,21-77,30); use=FStar.UInt.fst(38,2-38,36)
               (= (Prims.op_Addition @x1 (BoxInt 1)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(38,2-38,36)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(38,2-38,36)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(38,2-38,36)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(38,2-38,36)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(38,2-38,36)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
             ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(38,2-38,36)
             (forall ((@x4 Term))
              (! (implies
                (implies
                 ;; def=FStar.UInt.fst(38,2-38,36); use=FStar.UInt.fst(38,2-38,36)
                 (=
                  @x4
                  (let ((@lb5 (Prims.op_LessThan @x1 (FStar.UInt.max_int @x0))))
                   (ite (= @lb5 (BoxBool true)) (Prims.op_Addition @x1 (BoxInt 1)) (BoxInt 0))))
                 ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (FStar.UInt.uint_t @x0))
                     ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                     (= @x5 @x4))
                    ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                    (Valid
                     ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                     (ApplyTT @x2 @x5)))
                   :qid @query.5)))
                ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(38,2-38,36)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(38,2-38,36)
                 (ApplyTT @x3 @x4)))
               :weight 0
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(38,2-38,36)
            (and
             (implies
              ;; def=FStar.UInt.fst(38,5-38,18); use=FStar.UInt.fst(38,5-38,18)
              (= (Prims.op_LessThan @x1 (FStar.UInt.max_int @x0)) (BoxBool true))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(38,2-38,36)
              (and
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(38,24-38,29)
               (or
                label_3
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(38,24-38,29)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(38,24-38,29)
                 (FStar.UInt.size (Prims.op_Addition @x1 (BoxInt 1)) @x0)))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(38,2-38,36)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (FStar.UInt.uint_t @x0))
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(38,2-38,36)
                   (= @x4 (Prims.op_Addition @x1 (BoxInt 1))))
                  ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fst(38,2-38,36)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fst(38,2-38,36)
                   (ApplyTT @x3 @x4)))
                 :qid @query.6))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(38,2-38,36)
              (not
               ;; def=FStar.UInt.fst(38,5-38,18); use=FStar.UInt.fst(38,5-38,18)
               (= (Prims.op_LessThan @x1 (FStar.UInt.max_int @x0)) (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fst(38,2-38,36)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.bool)
                  ;; def=FStar.UInt.fst(38,5-38,36); use=FStar.UInt.fst(38,5-38,36)
                  (= (Prims.op_LessThan @x1 (FStar.UInt.max_int @x0)) @x4))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(38,2-38,36)
                 (and
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(38,35-38,36)
                  (or
                   label_4
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(38,35-38,36)
                   (Valid
                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(38,35-38,36)
                    (FStar.UInt.size (BoxInt 0) @x0)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(38,2-38,36)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 Prims.int)
                     ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(38,2-38,36)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(38,2-38,36)
                      (ApplyTT @x3 @x5)))
                    :qid @query.8))))
                :qid @query.7)))))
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

; QUERY ID: (FStar.UInt.incr_underspec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_GreaterThan (Term Term) Term)
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
; free var typing
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid typing_Prims.op_GreaterThan))
  :named typing_Prims.op_GreaterThan))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.UInt.uint_t n)).
;     a > FStar.UInt.min_int n /\
;     (forall (pure_result: FStar.UInt.uint_t n). a - 1 = pure_result ==> p pure_result) ==>
;     (forall (k: Prims.pure_post (FStar.UInt.uint_t n)).
;         (forall (x: FStar.UInt.uint_t n). {:pattern Prims.guard_free (k x)}
;             (x ==
;               (match a > FStar.UInt.min_int n with
;                 | true -> a - 1
;                 | _ -> 0) ==>
;               (forall (return_val: FStar.UInt.uint_t n). return_val == x ==> p return_val)) ==>
;             k x) ==>
;         (a > FStar.UInt.min_int n == true ==>
;           FStar.UInt.size (a - 1) n /\
;           (forall (return_val: FStar.UInt.uint_t n). return_val == a - 1 ==> k return_val)) /\
;         (~(a > FStar.UInt.min_int n = true) ==>
;           (forall (b: Prims.bool).
;               a > FStar.UInt.min_int n == b ==>
;               FStar.UInt.size 0 n /\ (forall (any_result: Prims.int). k any_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let decr_underspec’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
          ;; def=FStar.UInt.fsti(80,12-80,33); use=FStar.UInt.fst(41,2-41,36)
          (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.UInt.min_int @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(41,2-41,36)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 (FStar.UInt.uint_t @x0)))
              ;; def=FStar.UInt.fsti(81,21-81,30); use=FStar.UInt.fst(41,2-41,36)
              (or
               label_2
               ;; def=FStar.UInt.fsti(81,21-81,30); use=FStar.UInt.fst(41,2-41,36)
               (= (Prims.op_Subtraction @x1 (BoxInt 1)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(41,2-41,36)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(41,2-41,36)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(41,2-41,36)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(41,2-41,36)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(41,2-41,36)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
             ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(41,2-41,36)
             (forall ((@x4 Term))
              (! (implies
                (implies
                 ;; def=FStar.UInt.fst(41,2-41,36); use=FStar.UInt.fst(41,2-41,36)
                 (=
                  @x4
                  (let ((@lb5 (Prims.op_GreaterThan @x1 (FStar.UInt.min_int @x0))))
                   (ite (= @lb5 (BoxBool true)) (Prims.op_Subtraction @x1 (BoxInt 1)) (BoxInt 0))))
                 ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (FStar.UInt.uint_t @x0))
                     ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                     (= @x5 @x4))
                    ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                    (Valid
                     ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                     (ApplyTT @x2 @x5)))
                   :qid @query.5)))
                ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(41,2-41,36)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(41,2-41,36)
                 (ApplyTT @x3 @x4)))
               :weight 0
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(41,2-41,36)
            (and
             (implies
              ;; def=FStar.UInt.fst(41,5-41,18); use=FStar.UInt.fst(41,5-41,18)
              (= (Prims.op_GreaterThan @x1 (FStar.UInt.min_int @x0)) (BoxBool true))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(41,2-41,36)
              (and
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(41,24-41,29)
               (or
                label_3
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(41,24-41,29)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(41,24-41,29)
                 (FStar.UInt.size (Prims.op_Subtraction @x1 (BoxInt 1)) @x0)))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(41,2-41,36)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (FStar.UInt.uint_t @x0))
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(41,2-41,36)
                   (= @x4 (Prims.op_Subtraction @x1 (BoxInt 1))))
                  ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fst(41,2-41,36)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fst(41,2-41,36)
                   (ApplyTT @x3 @x4)))
                 :qid @query.6))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(41,2-41,36)
              (not
               ;; def=FStar.UInt.fst(41,5-41,18); use=FStar.UInt.fst(41,5-41,18)
               (= (Prims.op_GreaterThan @x1 (FStar.UInt.min_int @x0)) (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fst(41,2-41,36)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.bool)
                  ;; def=FStar.UInt.fst(41,5-41,36); use=FStar.UInt.fst(41,5-41,36)
                  (= (Prims.op_GreaterThan @x1 (FStar.UInt.min_int @x0)) @x4))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(41,2-41,36)
                 (and
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(41,35-41,36)
                  (or
                   label_4
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(41,35-41,36)
                   (Valid
                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(41,35-41,36)
                    (FStar.UInt.size (BoxInt 0) @x0)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(41,2-41,36)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 Prims.int)
                     ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(41,2-41,36)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(41,2-41,36)
                      (ApplyTT @x3 @x5)))
                    :qid @query.8))))
                :qid @query.7)))))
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

; QUERY ID: (FStar.UInt.decr_underspec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.nonzero () Term)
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 n > 0 ==> Prims.pow2 n <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 n ==>
;       (forall (any_result: Prims.int).
;           (a + 1) % Prims.pow2 n == any_result ==> FStar.UInt.size ((a + 1) % Prims.pow2 n) n))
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
      (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(83,54-83,72)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(83,64-83,72)
        (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(83,64-83,72)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(83,64-83,72)
         (not (= (Prims.pow2 @x0) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(83,54-83,72)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(83,54-83,72)
           (= @x2 (Prims.pow2 @x0)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(83,54-83,72)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.int)
              ;; def=FStar.UInt.fsti(83,41-83,72); use=FStar.UInt.fsti(83,54-83,72)
              (= (Prims.op_Modulus (Prims.op_Addition @x1 (BoxInt 1)) (Prims.pow2 @x0)) @x3))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(83,54-83,72)
             (or
              label_2
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(83,54-83,72)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(83,54-83,72)
               (FStar.UInt.size
                (Prims.op_Modulus (Prims.op_Addition @x1 (BoxInt 1)) (Prims.pow2 @x0))
                @x0))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.incr_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 n > 0 ==> Prims.pow2 n <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 n ==>
;       (forall (any_result: Prims.int).
;           (a - 1) % Prims.pow2 n == any_result ==> FStar.UInt.size ((a - 1) % Prims.pow2 n) n))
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
      (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(85,54-85,72)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(85,64-85,72)
        (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(85,64-85,72)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(85,64-85,72)
         (not (= (Prims.pow2 @x0) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(85,54-85,72)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(85,54-85,72)
           (= @x2 (Prims.pow2 @x0)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(85,54-85,72)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.int)
              ;; def=FStar.UInt.fsti(85,41-85,72); use=FStar.UInt.fsti(85,54-85,72)
              (= (Prims.op_Modulus (Prims.op_Subtraction @x1 (BoxInt 1)) (Prims.pow2 @x0)) @x3))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(85,54-85,72)
             (or
              label_2
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(85,54-85,72)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(85,54-85,72)
               (FStar.UInt.size
                (Prims.op_Modulus (Prims.op_Subtraction @x1 (BoxInt 1)) (Prims.pow2 @x0))
                @x0))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.decr_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.UInt.uint_t n)).
;     FStar.UInt.size (a + b) n /\ (forall (pure_result: FStar.UInt.uint_t n). p pure_result) ==>
;     FStar.UInt.size (a + b) n /\
;     (forall (return_val: FStar.UInt.uint_t n). return_val == a + b ==> p return_val)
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
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
          ;; def=FStar.UInt.fsti(89,12-89,28); use=FStar.UInt.fsti(91,5-91,10)
          (Valid
           ;; def=FStar.UInt.fsti(89,12-89,28); use=FStar.UInt.fsti(91,5-91,10)
           (FStar.UInt.size (Prims.op_Addition @x1 @x2) @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fsti(91,5-91,10)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 (FStar.UInt.uint_t @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(91,5-91,10)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(91,5-91,10)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(91,5-91,10)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(91,5-91,10)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(91,5-91,10)
         (and
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(91,5-91,10)
          (or
           label_2
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(91,5-91,10)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(91,5-91,10)
            (FStar.UInt.size (Prims.op_Addition @x1 @x2) @x0)))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(91,5-91,10)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.UInt.uint_t @x0))
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(91,5-91,10)
              (= @x4 (Prims.op_Addition @x1 @x2)))
             ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fsti(91,5-91,10)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fsti(91,5-91,10)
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

; QUERY ID: (FStar.UInt.add, 1)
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
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.UInt.uint_t n)).
;     (forall (pure_result: FStar.UInt.uint_t n).
;         (FStar.UInt.size (a + b) n ==> a + b = pure_result) ==> p pure_result) ==>
;     (forall (k: Prims.pure_post (FStar.UInt.uint_t n)).
;         (forall (x: FStar.UInt.uint_t n). {:pattern Prims.guard_free (k x)}
;             (x ==
;               (match FStar.UInt.fits (a + b) n with
;                 | true -> a + b
;                 | _ -> 0) ==>
;               (forall (return_val: FStar.UInt.uint_t n). return_val == x ==> p return_val)) ==>
;             k x) ==>
;         (FStar.UInt.fits (a + b) n == true ==>
;           FStar.UInt.size (a + b) n /\
;           (forall (return_val: FStar.UInt.uint_t n). return_val == a + b ==> k return_val)) /\
;         (~(FStar.UInt.fits (a + b) n = true) ==>
;           (forall (b: Prims.bool).
;               FStar.UInt.fits (a + b) n == b ==>
;               FStar.UInt.size 0 n /\ (forall (any_result: Prims.int). k any_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add_underspec’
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
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(44,2-44,35)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 (FStar.UInt.uint_t @x0)))
              (implies
               ;; def=FStar.UInt.fsti(96,4-96,18); use=FStar.UInt.fst(44,2-44,35)
               (Valid
                ;; def=FStar.UInt.fsti(96,4-96,18); use=FStar.UInt.fst(44,2-44,35)
                (FStar.UInt.size (Prims.op_Addition @x1 @x2) @x0))
               ;; def=FStar.UInt.fsti(96,23-96,32); use=FStar.UInt.fst(44,2-44,35)
               (or
                label_2
                ;; def=FStar.UInt.fsti(96,23-96,32); use=FStar.UInt.fst(44,2-44,35)
                (= (Prims.op_Addition @x1 @x2) @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(44,2-44,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(44,2-44,35)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(44,2-44,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(44,2-44,35)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(44,2-44,35)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
             ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(44,2-44,35)
             (forall ((@x5 Term))
              (! (implies
                (implies
                 ;; def=FStar.UInt.fst(44,2-44,35); use=FStar.UInt.fst(44,2-44,35)
                 (=
                  @x5
                  (let ((@lb6 (FStar.UInt.fits (Prims.op_Addition @x1 @x2) @x0)))
                   (ite (= @lb6 (BoxBool true)) (Prims.op_Addition @x1 @x2) (BoxInt 0))))
                 ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (FStar.UInt.uint_t @x0))
                     ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                     (= @x6 @x5))
                    ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                    (Valid
                     ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                     (ApplyTT @x3 @x6)))
                   :qid @query.5)))
                ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(44,2-44,35)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(44,2-44,35)
                 (ApplyTT @x4 @x5)))
               :weight 0
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(44,2-44,35)
            (and
             (implies
              ;; def=FStar.UInt.fst(44,5-44,17); use=FStar.UInt.fst(44,5-44,17)
              (= (FStar.UInt.fits (Prims.op_Addition @x1 @x2) @x0) (BoxBool true))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(44,2-44,35)
              (and
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(44,23-44,28)
               (or
                label_3
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(44,23-44,28)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(44,23-44,28)
                 (FStar.UInt.size (Prims.op_Addition @x1 @x2) @x0)))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(44,2-44,35)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (FStar.UInt.uint_t @x0))
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(44,2-44,35)
                   (= @x5 (Prims.op_Addition @x1 @x2)))
                  ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fst(44,2-44,35)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fst(44,2-44,35)
                   (ApplyTT @x4 @x5)))
                 :qid @query.6))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(44,2-44,35)
              (not
               ;; def=FStar.UInt.fst(44,5-44,17); use=FStar.UInt.fst(44,5-44,17)
               (= (FStar.UInt.fits (Prims.op_Addition @x1 @x2) @x0) (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fst(44,2-44,35)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.bool)
                  ;; def=FStar.UInt.fst(44,5-44,35); use=FStar.UInt.fst(44,5-44,35)
                  (= (FStar.UInt.fits (Prims.op_Addition @x1 @x2) @x0) @x5))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(44,2-44,35)
                 (and
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(44,34-44,35)
                  (or
                   label_4
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(44,34-44,35)
                   (Valid
                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(44,34-44,35)
                    (FStar.UInt.size (BoxInt 0) @x0)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(44,2-44,35)
                  (forall ((@x6 Term))
                   (! (implies
                     (HasType @x6 Prims.int)
                     ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(44,2-44,35)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(44,2-44,35)
                      (ApplyTT @x4 @x6)))
                    :qid @query.8))))
                :qid @query.7)))))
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

; QUERY ID: (FStar.UInt.add_underspec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 n > 0 ==> Prims.pow2 n <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 n ==>
;       (forall (any_result: Prims.int).
;           (a + b) % Prims.pow2 n == any_result ==> FStar.UInt.size ((a + b) % Prims.pow2 n) n))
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
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(99,2-99,20)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(99,12-99,20)
        (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(99,12-99,20)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(99,12-99,20)
         (not (= (Prims.pow2 @x0) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(99,2-99,20)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(99,2-99,20)
           (= @x3 (Prims.pow2 @x0)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(99,2-99,20)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.UInt.fsti(98,53-99,20); use=FStar.UInt.fsti(99,2-99,20)
              (= (Prims.op_Modulus (Prims.op_Addition @x1 @x2) (Prims.pow2 @x0)) @x4))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(99,2-99,20)
             (or
              label_2
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(99,2-99,20)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(99,2-99,20)
               (FStar.UInt.size (Prims.op_Modulus (Prims.op_Addition @x1 @x2) (Prims.pow2 @x0)) @x0))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.add_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.UInt.uint_t n)).
;     FStar.UInt.size (a - b) n /\ (forall (pure_result: FStar.UInt.uint_t n). p pure_result) ==>
;     FStar.UInt.size (a - b) n /\
;     (forall (return_val: FStar.UInt.uint_t n). return_val == a - b ==> p return_val)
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
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
          ;; def=FStar.UInt.fsti(103,12-103,28); use=FStar.UInt.fsti(105,4-105,9)
          (Valid
           ;; def=FStar.UInt.fsti(103,12-103,28); use=FStar.UInt.fsti(105,4-105,9)
           (FStar.UInt.size (Prims.op_Subtraction @x1 @x2) @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fsti(105,4-105,9)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 (FStar.UInt.uint_t @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(105,4-105,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(105,4-105,9)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(105,4-105,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(105,4-105,9)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(105,4-105,9)
         (and
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(105,4-105,9)
          (or
           label_2
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(105,4-105,9)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(105,4-105,9)
            (FStar.UInt.size (Prims.op_Subtraction @x1 @x2) @x0)))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(105,4-105,9)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.UInt.uint_t @x0))
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(105,4-105,9)
              (= @x4 (Prims.op_Subtraction @x1 @x2)))
             ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fsti(105,4-105,9)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fsti(105,4-105,9)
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

; QUERY ID: (FStar.UInt.sub, 1)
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
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.UInt.uint_t n)).
;     (forall (pure_result: FStar.UInt.uint_t n).
;         (FStar.UInt.size (a - b) n ==> a - b = pure_result) ==> p pure_result) ==>
;     (forall (k: Prims.pure_post (FStar.UInt.uint_t n)).
;         (forall (x: FStar.UInt.uint_t n). {:pattern Prims.guard_free (k x)}
;             (x ==
;               (match FStar.UInt.fits (a - b) n with
;                 | true -> a - b
;                 | _ -> 0) ==>
;               (forall (return_val: FStar.UInt.uint_t n). return_val == x ==> p return_val)) ==>
;             k x) ==>
;         (FStar.UInt.fits (a - b) n == true ==>
;           FStar.UInt.size (a - b) n /\
;           (forall (return_val: FStar.UInt.uint_t n). return_val == a - b ==> k return_val)) /\
;         (~(FStar.UInt.fits (a - b) n = true) ==>
;           (forall (b: Prims.bool).
;               FStar.UInt.fits (a - b) n == b ==>
;               FStar.UInt.size 0 n /\ (forall (any_result: Prims.int). k any_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sub_underspec’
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
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(47,2-47,35)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 (FStar.UInt.uint_t @x0)))
              (implies
               ;; def=FStar.UInt.fsti(110,4-110,18); use=FStar.UInt.fst(47,2-47,35)
               (Valid
                ;; def=FStar.UInt.fsti(110,4-110,18); use=FStar.UInt.fst(47,2-47,35)
                (FStar.UInt.size (Prims.op_Subtraction @x1 @x2) @x0))
               ;; def=FStar.UInt.fsti(110,23-110,32); use=FStar.UInt.fst(47,2-47,35)
               (or
                label_2
                ;; def=FStar.UInt.fsti(110,23-110,32); use=FStar.UInt.fst(47,2-47,35)
                (= (Prims.op_Subtraction @x1 @x2) @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(47,2-47,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(47,2-47,35)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(47,2-47,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(47,2-47,35)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(47,2-47,35)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
             ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(47,2-47,35)
             (forall ((@x5 Term))
              (! (implies
                (implies
                 ;; def=FStar.UInt.fst(47,2-47,35); use=FStar.UInt.fst(47,2-47,35)
                 (=
                  @x5
                  (let ((@lb6 (FStar.UInt.fits (Prims.op_Subtraction @x1 @x2) @x0)))
                   (ite (= @lb6 (BoxBool true)) (Prims.op_Subtraction @x1 @x2) (BoxInt 0))))
                 ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (FStar.UInt.uint_t @x0))
                     ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                     (= @x6 @x5))
                    ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                    (Valid
                     ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                     (ApplyTT @x3 @x6)))
                   :qid @query.5)))
                ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(47,2-47,35)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(47,2-47,35)
                 (ApplyTT @x4 @x5)))
               :weight 0
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(47,2-47,35)
            (and
             (implies
              ;; def=FStar.UInt.fst(47,5-47,17); use=FStar.UInt.fst(47,5-47,17)
              (= (FStar.UInt.fits (Prims.op_Subtraction @x1 @x2) @x0) (BoxBool true))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(47,2-47,35)
              (and
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(47,23-47,28)
               (or
                label_3
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(47,23-47,28)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(47,23-47,28)
                 (FStar.UInt.size (Prims.op_Subtraction @x1 @x2) @x0)))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(47,2-47,35)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (FStar.UInt.uint_t @x0))
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(47,2-47,35)
                   (= @x5 (Prims.op_Subtraction @x1 @x2)))
                  ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fst(47,2-47,35)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fst(47,2-47,35)
                   (ApplyTT @x4 @x5)))
                 :qid @query.6))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(47,2-47,35)
              (not
               ;; def=FStar.UInt.fst(47,5-47,17); use=FStar.UInt.fst(47,5-47,17)
               (= (FStar.UInt.fits (Prims.op_Subtraction @x1 @x2) @x0) (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fst(47,2-47,35)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.bool)
                  ;; def=FStar.UInt.fst(47,5-47,35); use=FStar.UInt.fst(47,5-47,35)
                  (= (FStar.UInt.fits (Prims.op_Subtraction @x1 @x2) @x0) @x5))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(47,2-47,35)
                 (and
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(47,34-47,35)
                  (or
                   label_4
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(47,34-47,35)
                   (Valid
                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(47,34-47,35)
                    (FStar.UInt.size (BoxInt 0) @x0)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(47,2-47,35)
                  (forall ((@x6 Term))
                   (! (implies
                     (HasType @x6 Prims.int)
                     ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(47,2-47,35)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(47,2-47,35)
                      (ApplyTT @x4 @x6)))
                    :qid @query.8))))
                :qid @query.7)))))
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

; QUERY ID: (FStar.UInt.sub_underspec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 n > 0 ==> Prims.pow2 n <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 n ==>
;       (forall (any_result: Prims.int).
;           (a - b) % Prims.pow2 n == any_result ==> FStar.UInt.size ((a - b) % Prims.pow2 n) n))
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
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(113,2-113,20)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(113,12-113,20)
        (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(113,12-113,20)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(113,12-113,20)
         (not (= (Prims.pow2 @x0) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(113,2-113,20)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(113,2-113,20)
           (= @x3 (Prims.pow2 @x0)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(113,2-113,20)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.UInt.fsti(112,53-113,20); use=FStar.UInt.fsti(113,2-113,20)
              (= (Prims.op_Modulus (Prims.op_Subtraction @x1 @x2) (Prims.pow2 @x0)) @x4))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(113,2-113,20)
             (or
              label_2
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(113,2-113,20)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(113,2-113,20)
               (FStar.UInt.size
                (Prims.op_Modulus (Prims.op_Subtraction @x1 @x2) (Prims.pow2 @x0))
                @x0))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.sub_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.UInt.uint_t n)).
;     FStar.UInt.size (a * b) n /\ (forall (pure_result: FStar.UInt.uint_t n). p pure_result) ==>
;     FStar.UInt.size (a * b) n /\
;     (forall (return_val: FStar.UInt.uint_t n). return_val == a * b ==> p return_val)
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
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
          ;; def=FStar.UInt.fsti(117,12-117,28); use=FStar.UInt.fsti(119,4-119,9)
          (Valid
           ;; def=FStar.UInt.fsti(117,12-117,28); use=FStar.UInt.fsti(119,4-119,9)
           (FStar.UInt.size (Prims.op_Star @x1 @x2) @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fsti(119,4-119,9)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 (FStar.UInt.uint_t @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(119,4-119,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(119,4-119,9)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(119,4-119,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(119,4-119,9)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(119,4-119,9)
         (and
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(119,4-119,9)
          (or
           label_2
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(119,4-119,9)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(119,4-119,9)
            (FStar.UInt.size (Prims.op_Star @x1 @x2) @x0)))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(119,4-119,9)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.UInt.uint_t @x0))
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(119,4-119,9)
              (= @x4 (Prims.op_Star @x1 @x2)))
             ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fsti(119,4-119,9)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fsti(119,4-119,9)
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

; QUERY ID: (FStar.UInt.mul, 1)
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
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.UInt.uint_t n)).
;     (forall (pure_result: FStar.UInt.uint_t n).
;         (FStar.UInt.size (a * b) n ==> a * b = pure_result) ==> p pure_result) ==>
;     (forall (k: Prims.pure_post (FStar.UInt.uint_t n)).
;         (forall (x: FStar.UInt.uint_t n). {:pattern Prims.guard_free (k x)}
;             (x ==
;               (match FStar.UInt.fits (a * b) n with
;                 | true -> a * b
;                 | _ -> 0) ==>
;               (forall (return_val: FStar.UInt.uint_t n). return_val == x ==> p return_val)) ==>
;             k x) ==>
;         (FStar.UInt.fits (a * b) n == true ==>
;           FStar.UInt.size (a * b) n /\
;           (forall (return_val: FStar.UInt.uint_t n). return_val == a * b ==> k return_val)) /\
;         (~(FStar.UInt.fits (a * b) n = true) ==>
;           (forall (b: Prims.bool).
;               FStar.UInt.fits (a * b) n == b ==>
;               FStar.UInt.size 0 n /\ (forall (any_result: Prims.int). k any_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul_underspec’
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
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(50,2-50,35)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 (FStar.UInt.uint_t @x0)))
              (implies
               ;; def=FStar.UInt.fsti(124,4-124,18); use=FStar.UInt.fst(50,2-50,35)
               (Valid
                ;; def=FStar.UInt.fsti(124,4-124,18); use=FStar.UInt.fst(50,2-50,35)
                (FStar.UInt.size (Prims.op_Star @x1 @x2) @x0))
               ;; def=FStar.UInt.fsti(124,23-124,32); use=FStar.UInt.fst(50,2-50,35)
               (or
                label_2
                ;; def=FStar.UInt.fsti(124,23-124,32); use=FStar.UInt.fst(50,2-50,35)
                (= (Prims.op_Star @x1 @x2) @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(50,2-50,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(50,2-50,35)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(50,2-50,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(50,2-50,35)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(50,2-50,35)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
             ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(50,2-50,35)
             (forall ((@x5 Term))
              (! (implies
                (implies
                 ;; def=FStar.UInt.fst(50,2-50,35); use=FStar.UInt.fst(50,2-50,35)
                 (=
                  @x5
                  (let ((@lb6 (FStar.UInt.fits (Prims.op_Star @x1 @x2) @x0)))
                   (ite (= @lb6 (BoxBool true)) (Prims.op_Star @x1 @x2) (BoxInt 0))))
                 ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (FStar.UInt.uint_t @x0))
                     ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                     (= @x6 @x5))
                    ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                    (Valid
                     ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                     (ApplyTT @x3 @x6)))
                   :qid @query.5)))
                ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(50,2-50,35)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(50,2-50,35)
                 (ApplyTT @x4 @x5)))
               :weight 0
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(50,2-50,35)
            (and
             (implies
              ;; def=FStar.UInt.fst(50,5-50,17); use=FStar.UInt.fst(50,5-50,17)
              (= (FStar.UInt.fits (Prims.op_Star @x1 @x2) @x0) (BoxBool true))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(50,2-50,35)
              (and
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(50,23-50,28)
               (or
                label_3
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(50,23-50,28)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(50,23-50,28)
                 (FStar.UInt.size (Prims.op_Star @x1 @x2) @x0)))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(50,2-50,35)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (FStar.UInt.uint_t @x0))
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(50,2-50,35)
                   (= @x5 (Prims.op_Star @x1 @x2)))
                  ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fst(50,2-50,35)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fst(50,2-50,35)
                   (ApplyTT @x4 @x5)))
                 :qid @query.6))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(50,2-50,35)
              (not
               ;; def=FStar.UInt.fst(50,5-50,17); use=FStar.UInt.fst(50,5-50,17)
               (= (FStar.UInt.fits (Prims.op_Star @x1 @x2) @x0) (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fst(50,2-50,35)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.bool)
                  ;; def=FStar.UInt.fst(50,5-50,35); use=FStar.UInt.fst(50,5-50,35)
                  (= (FStar.UInt.fits (Prims.op_Star @x1 @x2) @x0) @x5))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(50,2-50,35)
                 (and
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(50,34-50,35)
                  (or
                   label_4
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(50,34-50,35)
                   (Valid
                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(50,34-50,35)
                    (FStar.UInt.size (BoxInt 0) @x0)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(50,2-50,35)
                  (forall ((@x6 Term))
                   (! (implies
                     (HasType @x6 Prims.int)
                     ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(50,2-50,35)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(50,2-50,35)
                      (ApplyTT @x4 @x6)))
                    :qid @query.8))))
                :qid @query.7)))))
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

; QUERY ID: (FStar.UInt.mul_underspec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   (Prims.pow2 n > 0 ==> Prims.pow2 n <> 0) /\
;   (forall (return_val: Prims.nonzero).
;       return_val == Prims.pow2 n ==>
;       (forall (any_result: Prims.int).
;           a * b % Prims.pow2 n == any_result ==> FStar.UInt.size (a * b % Prims.pow2 n) n))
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
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(127,2-127,20)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(127,12-127,20)
        (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(127,12-127,20)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(127,12-127,20)
         (not (= (Prims.pow2 @x0) (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(127,2-127,20)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.nonzero)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(127,2-127,20)
           (= @x3 (Prims.pow2 @x0)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(127,2-127,20)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.UInt.fsti(126,53-127,20); use=FStar.UInt.fsti(127,2-127,20)
              (= (Prims.op_Modulus (Prims.op_Star @x1 @x2) (Prims.pow2 @x0)) @x4))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(127,2-127,20)
             (or
              label_2
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(127,2-127,20)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(127,2-127,20)
               (FStar.UInt.size (Prims.op_Modulus (Prims.op_Star @x1 @x2) (Prims.pow2 @x0)) @x0))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.mul_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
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
; refinement kinding
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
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
; Encoding query formula : forall (a: Prims.nat) (b: Prims.pos) (_: Prims.squash (a < b * b)).
;   (* - Could not prove post-condition *) b > 0 ==> b <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.lt_square_div_lt’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt.fsti(130,0-132,23); use=FStar.UInt.fsti(130,0-132,23)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.pos)
       (HasType @x2 (Prims.squash (Prims.b2t (Prims.op_LessThan @x0 (Prims.op_Star @x1 @x1)))))
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(132,16-132,17)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(132,16-132,17)
      (or
       label_1
       ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(132,16-132,17)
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

; QUERY ID: (FStar.UInt.lt_square_div_lt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Division (Term Term) Term)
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.nat) (b: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     a < b * b /\ (forall (pure_result: Prims.unit). a / b < b ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lt_square_div_lt’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.UInt.fsti(131,12-131,23); use=FStar.UInt.fst(53,27-53,29)
          (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (Prims.op_Star @x1 @x1)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(53,27-53,29)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt.fsti(132,11-132,22); use=FStar.UInt.fst(53,27-53,29)
              (or
               label_2
               ;; def=FStar.UInt.fsti(132,11-132,22); use=FStar.UInt.fst(53,27-53,29)
               (< (BoxInt_proj_0 (Prims.op_Division @x0 @x1)) (BoxInt_proj_0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(53,27-53,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(53,27-53,29)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(53,27-53,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(53,27-53,29)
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

; QUERY ID: (FStar.UInt.lt_square_div_lt, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun Tm_refine_7a4c9c81abfe8561837c8de08a5d08be (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lemmas.fsti(43,38-43,61); use=FStar.UInt.fsti(136,20-136,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_7a4c9c81abfe8561837c8de08a5d08be @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7a4c9c81abfe8561837c8de08a5d08be @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7a4c9c81abfe8561837c8de08a5d08be))
  :named refinement_kinding_Tm_refine_7a4c9c81abfe8561837c8de08a5d08be))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lemmas.fsti(43,38-43,61); use=FStar.UInt.fsti(136,20-136,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a4c9c81abfe8561837c8de08a5d08be @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x2 @x1))
      (BoxBool_proj_0 (Prims.op_LessThan @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a4c9c81abfe8561837c8de08a5d08be @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_7a4c9c81abfe8561837c8de08a5d08be))
  :named refinement_interpretation_Tm_refine_7a4c9c81abfe8561837c8de08a5d08be))
; haseq for Tm_refine_7a4c9c81abfe8561837c8de08a5d08be
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lemmas.fsti(43,38-43,61); use=FStar.UInt.fsti(136,20-136,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7a4c9c81abfe8561837c8de08a5d08be @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7a4c9c81abfe8561837c8de08a5d08be @x0 @x1))))
    :qid haseqTm_refine_7a4c9c81abfe8561837c8de08a5d08be))
  :named haseqTm_refine_7a4c9c81abfe8561837c8de08a5d08be))
; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   (FStar.UInt.size a n ==> a >= 0) /\
;   (forall (any_result: FStar.UInt.uint_t n).
;       a == any_result ==>
;       (FStar.UInt.size b n ==> b >= 0) /\
;       (forall (any_result: FStar.UInt.uint_t n).
;           b == any_result ==>
;           (Prims.pow2 n > 0 ==> Prims.pow2 n >= 0 /\ a < Prims.pow2 n && b < Prims.pow2 n) /\
;           (forall (return_val: k: Prims.nat{a < k && b < k}).
;               return_val == Prims.pow2 n ==>
;               (forall (pure_result: Prims.unit).
;                   a * b < Prims.pow2 n * Prims.pow2 n ==>
;                   a * b >= 0 /\
;                   (forall (return_val: Prims.nat).
;                       return_val == a * b ==>
;                       a * b < Prims.pow2 n * Prims.pow2 n /\
;                       (forall (pure_result: Prims.unit).
;                           a * b / Prims.pow2 n < Prims.pow2 n ==>
;                           (Prims.pow2 n > 0 ==> Prims.pow2 n <> 0) /\
;                           (forall (return_val: Prims.nonzero).
;                               return_val == Prims.pow2 n ==>
;                               (forall (any_result: Prims.int).
;                                   a * b / Prims.pow2 n == any_result ==>
;                                   FStar.UInt.size (a * b / Prims.pow2 n) n))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul_div’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(136,2-138,20)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(136,38-136,39)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(136,38-136,39)
         (FStar.UInt.size @x1 @x0))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(136,38-136,39)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(136,38-136,39)
         (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(136,2-138,20)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (FStar.UInt.uint_t @x0))
           ;; def=FStar.Math.Lemmas.fsti(43,23-43,24); use=FStar.UInt.fsti(136,2-138,20)
           (= @x1 @x3))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(136,2-138,20)
          (and
           (implies
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(136,40-136,41)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(136,40-136,41)
             (FStar.UInt.size @x2 @x0))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(136,40-136,41)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(136,40-136,41)
             (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(136,2-138,20)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (FStar.UInt.uint_t @x0))
               ;; def=FStar.Math.Lemmas.fsti(43,31-43,32); use=FStar.UInt.fsti(136,2-138,20)
               (= @x2 @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(136,2-138,20)
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(136,42-136,50)
                (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=FStar.Math.Lemmas.fsti(43,45-43,59); use=FStar.UInt.fsti(136,42-136,50)
                (and
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(136,42-136,50)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(136,42-136,50)
                  (>= (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=FStar.UInt.fsti(136,42-136,50); use=FStar.UInt.fsti(136,42-136,50)
                 (or label_4 (BoxBool_proj_0 (Prims.op_LessThan @x1 (Prims.pow2 @x0))))
                 ;; def=FStar.UInt.fsti(136,42-136,50); use=FStar.UInt.fsti(136,42-136,50)
                 (or label_5 (BoxBool_proj_0 (Prims.op_LessThan @x2 (Prims.pow2 @x0))))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(136,2-138,20)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (Tm_refine_7a4c9c81abfe8561837c8de08a5d08be @x1 @x2))
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(136,2-138,20)
                   (= @x5 (Prims.pow2 @x0)))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fsti(136,20-136,37)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.unit)
                      ;; def=FStar.Math.Lemmas.fsti(44,10-44,25); use=FStar.UInt.fsti(136,20-136,37)
                      (<
                       (BoxInt_proj_0 (Prims.op_Star @x1 @x2))
                       (BoxInt_proj_0 (Prims.op_Star (Prims.pow2 @x0) (Prims.pow2 @x0)))))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(136,2-138,20)
                     (and
                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(137,19-137,26)
                      (or
                       label_6
                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(137,19-137,26)
                       (>= (BoxInt_proj_0 (Prims.op_Star @x1 @x2)) (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(136,2-138,20)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 Prims.nat)
                          ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(136,2-138,20)
                          (= @x7 (Prims.op_Star @x1 @x2)))
                         ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fsti(137,2-137,18)
                         (and
                          ;; def=FStar.UInt.fsti(131,12-131,23); use=FStar.UInt.fsti(137,2-137,18)
                          (or
                           label_7
                           ;; def=FStar.UInt.fsti(131,12-131,23); use=FStar.UInt.fsti(137,2-137,18)
                           (<
                            (BoxInt_proj_0 (Prims.op_Star @x1 @x2))
                            (BoxInt_proj_0 (Prims.op_Star (Prims.pow2 @x0) (Prims.pow2 @x0)))))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fsti(137,2-137,18)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType @x8 Prims.unit)
                              ;; def=FStar.UInt.fsti(132,11-132,22); use=FStar.UInt.fsti(137,2-137,18)
                              (<
                               (BoxInt_proj_0
                                (Prims.op_Division (Prims.op_Star @x1 @x2) (Prims.pow2 @x0)))
                               (BoxInt_proj_0 (Prims.pow2 @x0))))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(136,2-138,20)
                             (and
                              (implies
                               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(138,12-138,20)
                               (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0)))
                               ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(138,12-138,20)
                               (or
                                label_8
                                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(138,12-138,20)
                                (not (= (Prims.pow2 @x0) (BoxInt 0)))))
                              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(136,2-138,20)
                              (forall ((@x9 Term))
                               (! (implies
                                 (and
                                  (HasType @x9 Prims.nonzero)
                                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(136,2-138,20)
                                  (= @x9 (Prims.pow2 @x0)))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(136,2-138,20)
                                 (forall ((@x10 Term))
                                  (! (implies
                                    (and
                                     (HasType @x10 Prims.int)
                                     ;; def=FStar.UInt.fsti(135,53-138,20); use=FStar.UInt.fsti(136,2-138,20)
                                     (=
                                      (Prims.op_Division (Prims.op_Star @x1 @x2) (Prims.pow2 @x0))
                                      @x10))
                                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(138,2-138,20)
                                    (or
                                     label_9
                                     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(138,2-138,20)
                                     (Valid
                                      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(138,2-138,20)
                                      (FStar.UInt.size
                                       (Prims.op_Division (Prims.op_Star @x1 @x2) (Prims.pow2 @x0))
                                       @x0))))
                                   :qid @query.8)))
                                :qid @query.7))))
                            :qid @query.6))))
                        :qid @query.5))))
                    :qid @query.4)))
                 :qid @query.3))))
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

; QUERY ID: (FStar.UInt.mul_div, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0722e9115d2a1be8d90527397d01011c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x2))
      ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt.fsti(142,42-142,48)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2)))
    :qid refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
; haseq for Tm_refine_0722e9115d2a1be8d90527397d01011c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))))
    :qid haseqTm_refine_0722e9115d2a1be8d90527397d01011c))
  :named haseqTm_refine_0722e9115d2a1be8d90527397d01011c))

(declare-fun Tm_refine_693116648c1f9b5fcab07765c8f28982 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.UInt.fsti(145,4-145,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_693116648c1f9b5fcab07765c8f28982 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_693116648c1f9b5fcab07765c8f28982 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_693116648c1f9b5fcab07765c8f28982))
  :named refinement_kinding_Tm_refine_693116648c1f9b5fcab07765c8f28982))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.UInt.fsti(145,4-145,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_693116648c1f9b5fcab07765c8f28982 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x4))
      ;; def=FStar.UInt.fsti(143,12-143,28); use=FStar.UInt.fsti(145,4-145,9)
      (Valid
       ;; def=FStar.UInt.fsti(143,12-143,28); use=FStar.UInt.fsti(145,4-145,9)
       (FStar.UInt.size (Prims.op_Division @x2 @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_693116648c1f9b5fcab07765c8f28982 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_693116648c1f9b5fcab07765c8f28982))
  :named refinement_interpretation_Tm_refine_693116648c1f9b5fcab07765c8f28982))
; haseq for Tm_refine_693116648c1f9b5fcab07765c8f28982
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.UInt.fsti(145,4-145,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_693116648c1f9b5fcab07765c8f28982 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x2))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_693116648c1f9b5fcab07765c8f28982 @x0 @x1 @x2))))
    :qid haseqTm_refine_693116648c1f9b5fcab07765c8f28982))
  :named haseqTm_refine_693116648c1f9b5fcab07765c8f28982))

; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n {b <> 0}).
;   (FStar.UInt.size b n /\ b <> 0 ==> b <> 0) /\
;   (forall (any_result: b: FStar.UInt.uint_t n {b <> 0}).
;       b == any_result ==>
;       (forall (any_result: Prims.int).
;           a / b == any_result ==>
;           (forall (any_result: Prims.prop).
;               FStar.UInt.size (a / b) n == any_result ==>
;               (forall (_: FStar.UInt.uint_t n).
;                   (* - Subtyping check failed\n  - Expected type Prims.nonzero got type b: uint_t n {b <> 0} *)
;                   FStar.UInt.size b n /\ b <> 0 ==> b <> 0) /\
;               (forall (c: _: FStar.UInt.uint_t n {FStar.UInt.size (a / b) n}).
;                   (* - Could not prove post-condition *)
;                   b <> 0 ==> FStar.UInt.size b n /\ b <> 0 ==> b <> 0)))) /\
;   (forall (p: Prims.pure_post (FStar.UInt.uint_t n)).
;       FStar.UInt.size (a / b) n /\
;       (forall (pure_result: FStar.UInt.uint_t n). (b <> 0 ==> a / b = pure_result) ==> p pure_result
;       ) ==>
;       (FStar.UInt.size b n /\ b <> 0 ==> b <> 0) /\
;       (forall (any_result: b: FStar.UInt.uint_t n {b <> 0}).
;           b == any_result ==>
;           (forall (any_result: Prims.int).
;               a / b == any_result ==>
;               FStar.UInt.size (a / b) n /\
;               (forall (return_val: FStar.UInt.uint_t n).
;                   return_val == a / b ==>
;                   return_val == a / b ==>
;                   (forall (return_val: FStar.UInt.uint_t n).
;                       return_val == return_val ==> p return_val)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       (implies
        ;; def=FStar.UInt.fsti(53,28-142,48); use=FStar.UInt.fsti(145,4-145,9)
        (and
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(145,4-145,9)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(145,4-145,9)
          (FStar.UInt.size @x2 @x0))
         ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt.fsti(145,4-145,9)
         (not (= @x2 (BoxInt 0))))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(143,23-143,24)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(145,4-145,9)
         (not (= @x2 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(145,4-145,9)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
           ;; def=FStar.UInt.fsti(145,4-145,9); use=FStar.UInt.fsti(145,4-145,9)
           (= @x2 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(145,4-145,9)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.UInt.fsti(49,10-143,25); use=FStar.UInt.fsti(145,4-145,9)
              (= (Prims.op_Division @x1 @x2) @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(145,4-145,9)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.prop)
                 ;; def=Prims.fst(407,23-407,26); use=FStar.UInt.fsti(145,4-145,9)
                 (= (FStar.UInt.size (Prims.op_Division @x1 @x2) @x0) @x5))
                ;; def=FStar.UInt.fsti(145,4-145,9); use=FStar.UInt.fsti(145,4-145,9)
                (and
                 ;; def=FStar.UInt.fsti(144,21-144,41); use=FStar.UInt.fsti(145,4-145,9)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (FStar.UInt.uint_t @x0))
                     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(145,4-145,9)
                     (Valid
                      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(145,4-145,9)
                      (FStar.UInt.size @x2 @x0))
                     ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt.fsti(145,4-145,9)
                     (not (= @x2 (BoxInt 0))))
                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(143,23-143,24)
                    (or
                     label_2
                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(145,4-145,9)
                     (not (= @x2 (BoxInt 0)))))
                   :qid @query.4))
                 ;; def=FStar.UInt.fsti(145,4-145,9); use=FStar.UInt.fsti(145,4-145,9)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (Tm_refine_693116648c1f9b5fcab07765c8f28982 @x1 @x2 @x0))
                     ;; def=FStar.UInt.fsti(144,21-144,27); use=FStar.UInt.fsti(145,4-145,9)
                     (not (= @x2 (BoxInt 0)))
                     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(145,4-145,9)
                     (Valid
                      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(145,4-145,9)
                      (FStar.UInt.size @x2 @x0))
                     ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt.fsti(145,4-145,9)
                     (not (= @x2 (BoxInt 0))))
                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(144,36-144,37)
                    (or
                     label_3
                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(145,4-145,9)
                     (not (= @x2 (BoxInt 0)))))
                   :qid @query.5))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
           ;; def=FStar.UInt.fsti(143,12-143,28); use=FStar.UInt.fsti(145,4-145,9)
           (Valid
            ;; def=FStar.UInt.fsti(143,12-143,28); use=FStar.UInt.fsti(145,4-145,9)
            (FStar.UInt.size (Prims.op_Division @x1 @x2) @x0))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fsti(145,4-145,9)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_4 (HasType @x4 (FStar.UInt.uint_t @x0)))
               (implies
                ;; def=FStar.UInt.fsti(144,21-144,27); use=FStar.UInt.fsti(145,4-145,9)
                (not (= @x2 (BoxInt 0)))
                ;; def=FStar.UInt.fsti(144,32-144,41); use=FStar.UInt.fsti(145,4-145,9)
                (or
                 label_5
                 ;; def=FStar.UInt.fsti(144,32-144,41); use=FStar.UInt.fsti(145,4-145,9)
                 (= (Prims.op_Division @x1 @x2) @x4))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(145,4-145,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(145,4-145,9)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(145,4-145,9)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fsti(145,4-145,9)
                (ApplyTT @x3 @x4)))
             :qid @query.7)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(145,4-145,9)
          (and
           (implies
            ;; def=FStar.UInt.fsti(53,28-142,48); use=FStar.UInt.fsti(145,8-145,9)
            (and
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(145,8-145,9)
             (Valid
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(145,8-145,9)
              (FStar.UInt.size @x2 @x0))
             ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt.fsti(145,8-145,9)
             (not (= @x2 (BoxInt 0))))
            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(145,8-145,9)
            (or
             label_6
             ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(145,8-145,9)
             (not (= @x2 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(145,4-145,9)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
               ;; def=FStar.UInt.fsti(145,4-145,9); use=FStar.UInt.fsti(145,4-145,9)
               (= @x2 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(145,4-145,9)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.int)
                  ;; def=FStar.UInt.fsti(142,58-145,9); use=FStar.UInt.fsti(145,4-145,9)
                  (= (Prims.op_Division @x1 @x2) @x5))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(145,4-145,9)
                 (and
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(145,4-145,9)
                  (or
                   label_7
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(145,4-145,9)
                   (Valid
                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(145,4-145,9)
                    (FStar.UInt.size (Prims.op_Division @x1 @x2) @x0)))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(145,4-145,9)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (FStar.UInt.uint_t @x0))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(145,4-145,9)
                      (= @x6 (Prims.op_Division @x1 @x2))
                      ;; def=FStar.UInt.fsti(142,58-145,9); use=FStar.UInt.fsti(145,4-145,9)
                      (= @x6 (Prims.op_Division @x1 @x2)))
                     ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (FStar.UInt.uint_t @x0))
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

; QUERY ID: (FStar.UInt.div, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_0722e9115d2a1be8d90527397d01011c (Term) Term)
; haseq for Tm_refine_0722e9115d2a1be8d90527397d01011c
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))))
    :qid haseqTm_refine_0722e9115d2a1be8d90527397d01011c))
  :named haseqTm_refine_0722e9115d2a1be8d90527397d01011c))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x2))
      ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt.fsti(142,42-142,48)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2)))
    :qid refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.nat)
;   (a: FStar.UInt.uint_t n)
;   (b: FStar.UInt.uint_t n {b <> 0})
;   (c: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   (b <> 0 ==> FStar.UInt.size b n /\ b <> 0 ==> b <> 0) /\
;   (b <> 0 /\ FStar.UInt.size (a / b) n ==> FStar.UInt.size b n /\ b <> 0 ==> b <> 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.div_underspec’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt.fsti(147,0-150,46); use=FStar.UInt.fsti(147,0-150,46)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
       (HasType @x3 (FStar.UInt.uint_t @x0)))
      ;; def=FStar.UInt.fsti(147,43-150,30); use=FStar.UInt.fsti(147,22-147,80)
      (and
       (implies
        (and
         ;; def=FStar.UInt.fsti(150,5-150,11); use=FStar.UInt.fsti(147,22-147,80)
         (not (= @x2 (BoxInt 0)))
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(147,22-147,80)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(147,22-147,80)
          (FStar.UInt.size @x2 @x0))
         ;; def=FStar.UInt.fsti(147,54-147,60); use=FStar.UInt.fsti(147,22-147,80)
         (not (= @x2 (BoxInt 0))))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(150,25-150,26)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(147,22-147,80)
         (not (= @x2 (BoxInt 0)))))
       (implies
        (and
         ;; def=FStar.UInt.fsti(150,5-150,11); use=FStar.UInt.fsti(147,22-147,80)
         (not (= @x2 (BoxInt 0)))
         ;; def=FStar.UInt.fsti(150,15-150,29); use=FStar.UInt.fsti(147,22-147,80)
         (Valid
          ;; def=FStar.UInt.fsti(150,15-150,29); use=FStar.UInt.fsti(147,22-147,80)
          (FStar.UInt.size (Prims.op_Division @x1 @x2) @x0))
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(147,22-147,80)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(147,22-147,80)
          (FStar.UInt.size @x2 @x0))
         ;; def=FStar.UInt.fsti(147,54-147,60); use=FStar.UInt.fsti(147,22-147,80)
         (not (= @x2 (BoxInt 0))))
        ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(150,39-150,40)
        (or
         label_2
         ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(147,22-147,80)
         (not (= @x2 (BoxInt 0)))))))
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

; QUERY ID: (FStar.UInt.div_underspec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (n: Prims.nat) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n {b <> 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.UInt.uint_t n)).
;     (forall (pure_result: FStar.UInt.uint_t n).
;         (b <> 0 /\ FStar.UInt.size (a / b) n ==> a / b = pure_result) ==> p pure_result) ==>
;     (FStar.UInt.size b n /\ b <> 0 ==> b <> 0) /\
;     (forall (any_result: b: FStar.UInt.uint_t n {b <> 0}).
;         b == any_result ==>
;         (forall (any_result: Prims.int).
;             a / b == any_result ==>
;             (forall (any_result: Prims.bool).
;                 FStar.UInt.fits (a / b) n == any_result ==>
;                 (forall (k: Prims.pure_post (FStar.UInt.uint_t n)).
;                     (forall (x: FStar.UInt.uint_t n). {:pattern Prims.guard_free (k x)}
;                         (x ==
;                           (match FStar.UInt.fits (a / b) n with
;                             | true -> a / b
;                             | _ -> 0) ==>
;                           (forall (return_val: FStar.UInt.uint_t n).
;                               return_val == x ==> p return_val)) ==>
;                         k x) ==>
;                     (FStar.UInt.fits (a / b) n == true ==>
;                       (FStar.UInt.size b n /\ b <> 0 ==> b <> 0) /\
;                       (forall (any_result: b: FStar.UInt.uint_t n {b <> 0}).
;                           b == any_result ==>
;                           (forall (any_result: Prims.int).
;                               a / b == any_result ==>
;                               FStar.UInt.size (a / b) n /\
;                               (forall (return_val: FStar.UInt.uint_t n).
;                                   return_val == a / b ==> k return_val)))) /\
;                     (~(FStar.UInt.fits (a / b) n = true) ==>
;                       (forall (b: Prims.bool).
;                           FStar.UInt.fits (a / b) n == b ==>
;                           FStar.UInt.size 0 n /\ (forall (any_result: Prims.int). k any_result))))))
;     )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div_underspec’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(56,2-56,37)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 (FStar.UInt.uint_t @x0)))
              (implies
               ;; def=FStar.UInt.fsti(150,4-150,30); use=FStar.UInt.fst(56,2-56,37)
               (and
                ;; def=FStar.UInt.fsti(150,5-150,11); use=FStar.UInt.fst(56,2-56,37)
                (not (= @x2 (BoxInt 0)))
                ;; def=FStar.UInt.fsti(150,15-150,29); use=FStar.UInt.fst(56,2-56,37)
                (Valid
                 ;; def=FStar.UInt.fsti(150,15-150,29); use=FStar.UInt.fst(56,2-56,37)
                 (FStar.UInt.size (Prims.op_Division @x1 @x2) @x0)))
               ;; def=FStar.UInt.fsti(150,35-150,44); use=FStar.UInt.fst(56,2-56,37)
               (or
                label_2
                ;; def=FStar.UInt.fsti(150,35-150,44); use=FStar.UInt.fst(56,2-56,37)
                (= (Prims.op_Division @x1 @x2) @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(56,2-56,37)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(56,2-56,37)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(56,2-56,37)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(56,2-56,37)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(56,2-56,37)
         (and
          (implies
           ;; def=FStar.UInt.fsti(53,28-147,60); use=FStar.UInt.fst(56,15-56,16)
           (and
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(56,15-56,16)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(56,15-56,16)
             (FStar.UInt.size @x2 @x0))
            ;; def=FStar.UInt.fsti(147,54-147,60); use=FStar.UInt.fst(56,15-56,16)
            (not (= @x2 (BoxInt 0))))
           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fst(56,15-56,16)
           (or
            label_3
            ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fst(56,15-56,16)
            (not (= @x2 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(56,2-56,37)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
              ;; def=FStar.UInt.fst(56,2-56,37); use=FStar.UInt.fst(56,2-56,37)
              (= @x2 @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(56,2-56,37)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.int)
                 ;; def=FStar.UInt.fsti(48,10-48,11); use=FStar.UInt.fst(56,2-56,37)
                 (= (Prims.op_Division @x1 @x2) @x5))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(56,2-56,37)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 Prims.bool)
                    ;; def=FStar.UInt.fst(56,5-56,19); use=FStar.UInt.fst(56,5-56,19)
                    (= (FStar.UInt.fits (Prims.op_Division @x1 @x2) @x0) @x6))
                   ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(56,2-56,37)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 (Prims.pure_post U_zero (FStar.UInt.uint_t @x0)))
                       ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(56,2-56,37)
                       (forall ((@x8 Term))
                        (! (implies
                          (implies
                           ;; def=FStar.UInt.fst(56,2-56,37); use=FStar.UInt.fst(56,2-56,37)
                           (=
                            @x8
                            (let ((@lb9 (FStar.UInt.fits (Prims.op_Division @x1 @x2) @x0)))
                             (ite (= @lb9 (BoxBool true)) (Prims.op_Division @x1 @x2) (BoxInt 0))))
                           ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 (FStar.UInt.uint_t @x0))
                               ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                               (= @x9 @x8))
                              ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                              (Valid
                               ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                               (ApplyTT @x3 @x9)))
                             :qid @query.8)))
                          ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(56,2-56,37)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(56,2-56,37)
                           (ApplyTT @x7 @x8)))
                         :weight 0
                         :pattern ((ApplyTT @x7 @x8))
                         :qid @query.7)))
                      ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(56,2-56,37)
                      (and
                       (implies
                        ;; def=FStar.UInt.fst(56,5-56,19); use=FStar.UInt.fst(56,5-56,19)
                        (= (FStar.UInt.fits (Prims.op_Division @x1 @x2) @x0) (BoxBool true))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(56,2-56,37)
                        (and
                         (implies
                          ;; def=FStar.UInt.fsti(53,28-147,60); use=FStar.UInt.fst(56,29-56,30)
                          (and
                           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(56,29-56,30)
                           (Valid
                            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(56,29-56,30)
                            (FStar.UInt.size @x2 @x0))
                           ;; def=FStar.UInt.fsti(147,54-147,60); use=FStar.UInt.fst(56,29-56,30)
                           (not (= @x2 (BoxInt 0))))
                          ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fst(56,29-56,30)
                          (or
                           label_4
                           ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fst(56,29-56,30)
                           (not (= @x2 (BoxInt 0)))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(56,2-56,37)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
                             ;; def=FStar.UInt.fst(56,2-56,37); use=FStar.UInt.fst(56,2-56,37)
                             (= @x2 @x8))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(56,2-56,37)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 Prims.int)
                                ;; def=FStar.UInt.fsti(147,70-147,80); use=FStar.UInt.fst(56,2-56,37)
                                (= (Prims.op_Division @x1 @x2) @x9))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(56,2-56,37)
                               (and
                                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(56,25-56,30)
                                (or
                                 label_5
                                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(56,25-56,30)
                                 (Valid
                                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(56,25-56,30)
                                  (FStar.UInt.size (Prims.op_Division @x1 @x2) @x0)))
                                ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(56,2-56,37)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (and
                                    (HasType @x10 (FStar.UInt.uint_t @x0))
                                    ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(56,2-56,37)
                                    (= @x10 (Prims.op_Division @x1 @x2)))
                                   ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fst(56,2-56,37)
                                   (Valid
                                    ;; def=Prims.fst(322,46-322,58); use=FStar.UInt.fst(56,2-56,37)
                                    (ApplyTT @x7 @x10)))
                                  :qid @query.11))))
                              :qid @query.10)))
                           :qid @query.9))))
                       (implies
                        ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(56,2-56,37)
                        (not
                         ;; def=FStar.UInt.fst(56,5-56,19); use=FStar.UInt.fst(56,5-56,19)
                         (= (FStar.UInt.fits (Prims.op_Division @x1 @x2) @x0) (BoxBool true)))
                        ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fst(56,2-56,37)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Prims.bool)
                            ;; def=FStar.UInt.fst(56,5-56,37); use=FStar.UInt.fst(56,5-56,37)
                            (= (FStar.UInt.fits (Prims.op_Division @x1 @x2) @x0) @x8))
                           ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(56,2-56,37)
                           (and
                            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(56,36-56,37)
                            (or
                             label_6
                             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(56,36-56,37)
                             (Valid
                              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fst(56,36-56,37)
                              (FStar.UInt.size (BoxInt 0) @x0)))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(56,2-56,37)
                            (forall ((@x9 Term))
                             (! (implies
                               (HasType @x9 Prims.int)
                               ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(56,2-56,37)
                               (Valid
                                ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(56,2-56,37)
                                (ApplyTT @x7 @x9)))
                              :qid @query.13))))
                          :qid @query.12)))))
                     :qid @query.6)))
                  :qid @query.5)))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.div_underspec, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.UInt.uint_t n).
;         (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *) n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n {b <> 0}).
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.prop).
;             FStar.UInt.size a n == any_result ==>
;             (n > 0 ==> n >= 0) /\
;             (forall (_: Prims.squash (FStar.UInt.size a n)).
;                 (* - Could not prove post-condition *)
;                 (FStar.UInt.size b n /\ b <> 0 ==> b <> 0) /\
;                 (forall (any_result: b: FStar.UInt.uint_t n {b <> 0}).
;                     b == any_result ==>
;                     (forall (any_result: Prims.int). a / b == any_result ==> n > 0 ==> n >= 0))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.div_size’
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
   ;; def=FStar.UInt.fsti(152,0-153,56); use=FStar.UInt.fsti(152,0-153,56)
   (and
    ;; def=FStar.UInt.fsti(152,0-153,56); use=FStar.UInt.fsti(152,0-153,56)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.UInt.fsti(152,0-153,56); use=FStar.UInt.fsti(152,0-153,56)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(152,33-152,34)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(152,33-152,34)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(152,33-152,34)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt.fsti(152,0-153,56); use=FStar.UInt.fsti(152,0-153,56)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.UInt.uint_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(152,47-152,48)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(152,47-152,48)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(152,47-152,48)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt.fsti(152,0-153,56); use=FStar.UInt.fsti(152,0-153,56)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(152,17-153,56)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(153,26-153,27)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(153,26-153,27)
         (or
          label_3
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(153,26-153,27)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(152,17-153,56)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 Prims.pos)
            ;; def=FStar.UInt.fsti(49,18-152,16); use=FStar.UInt.fsti(152,17-153,56)
            (= @x0 @x3))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(152,17-153,56)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.prop)
               ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.UInt.fsti(152,17-153,56)
               (= (FStar.UInt.size @x1 @x0) @x4))
              ;; def=FStar.UInt.fsti(152,17-153,56); use=FStar.UInt.fsti(152,17-153,56)
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(153,39-153,55)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(153,26-153,27)
                (or
                 label_4
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(153,39-153,55)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               ;; def=FStar.UInt.fsti(152,17-153,56); use=FStar.UInt.fsti(152,17-153,56)
               (forall ((@x5 Term))
                (! (implies
                  (HasType @x5 (Prims.squash (FStar.UInt.size @x1 @x0)))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(153,39-153,55)
                  (and
                   (implies
                    ;; def=FStar.UInt.fsti(53,28-152,55); use=FStar.UInt.fsti(153,50-153,51)
                    (and
                     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(153,50-153,51)
                     (Valid
                      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(153,50-153,51)
                      (FStar.UInt.size @x2 @x0))
                     ;; def=FStar.UInt.fsti(152,49-152,55); use=FStar.UInt.fsti(153,50-153,51)
                     (not (= @x2 (BoxInt 0))))
                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(153,50-153,51)
                    (or
                     label_5
                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt.fsti(153,50-153,51)
                     (not (= @x2 (BoxInt 0)))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(153,39-153,55)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
                       ;; def=FStar.UInt.fsti(153,39-153,55); use=FStar.UInt.fsti(153,39-153,55)
                       (= @x2 @x6))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(153,39-153,55)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 Prims.int)
                          ;; def=FStar.UInt.fsti(49,10-153,52); use=FStar.UInt.fsti(153,39-153,55)
                          (= (Prims.op_Division @x1 @x2) @x7)
                          ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(153,53-153,54)
                          (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(153,53-153,54)
                         (or
                          label_6
                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(153,53-153,54)
                          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                        :qid @query.7)))
                     :qid @query.6))))
                 :qid @query.5))))
             :qid @query.4)))
          :qid @query.3))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.div_size, 1)
; STATUS: unsat
