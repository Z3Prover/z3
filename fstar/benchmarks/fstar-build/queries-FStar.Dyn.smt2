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
(declare-fun FStar.Dyn.Mkvalue_type_bundle (Term Term) Term)
; Projector
(declare-fun FStar.Dyn.Mkvalue_type_bundle_@t (Term) Term)
; Projector
(declare-fun FStar.Dyn.Mkvalue_type_bundle_@x (Term) Term)
(declare-fun FStar.Dyn.__proj__Mkvalue_type_bundle__item__t (Term) Term)
; Constructor
(declare-fun FStar.Dyn.value_type_bundle () Term)
(declare-fun Non_total_Tm_arrow_f947ad0f1c9f53a4a424768da6a72eba (Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Dyn.Mkvalue_type_bundle ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 110)
  (=
   __@x0
   (FStar.Dyn.Mkvalue_type_bundle
    (FStar.Dyn.Mkvalue_type_bundle_@t __@x0)
    (FStar.Dyn.Mkvalue_type_bundle_@x __@x0)))))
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
;;; Fact-ids: Name FStar.Dyn.value_type_bundle; Namespace FStar.Dyn; Name FStar.Dyn.Mkvalue_type_bundle; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(25,10-25,27); use=FStar.Dyn.fst(25,10-25,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 110 (Term_constr_id (FStar.Dyn.Mkvalue_type_bundle @x0 @x1)))
    :pattern ((FStar.Dyn.Mkvalue_type_bundle @x0 @x1))
    :qid constructor_distinct_FStar.Dyn.Mkvalue_type_bundle))
  :named constructor_distinct_FStar.Dyn.Mkvalue_type_bundle))
; Constructor distinct
;;; Fact-ids: Name FStar.Dyn.value_type_bundle; Namespace FStar.Dyn; Name FStar.Dyn.Mkvalue_type_bundle; Namespace FStar.Dyn
(assert
 (! (= 104 (Term_constr_id FStar.Dyn.value_type_bundle))
  :named constructor_distinct_FStar.Dyn.value_type_bundle))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Dyn.value_type_bundle; Namespace FStar.Dyn; Name FStar.Dyn.Mkvalue_type_bundle; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(25,10-25,27); use=FStar.Dyn.fst(25,10-25,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Dyn.Mkvalue_type_bundle @x1 @x2) FStar.Dyn.value_type_bundle)
     (and (HasTypeFuel @u0 @x1 (Tm_type U_zero)) (HasTypeFuel @u0 @x2 @x1)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Dyn.Mkvalue_type_bundle @x1 @x2) FStar.Dyn.value_type_bundle))
    :qid data_elim_FStar.Dyn.Mkvalue_type_bundle))
  :named data_elim_FStar.Dyn.Mkvalue_type_bundle))
; data constructor typing intro
;;; Fact-ids: Name FStar.Dyn.value_type_bundle; Namespace FStar.Dyn; Name FStar.Dyn.Mkvalue_type_bundle; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(25,10-25,27); use=FStar.Dyn.fst(25,10-25,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x1 (Tm_type U_zero)) (HasTypeFuel @u0 @x2 @x1))
     (HasTypeFuel @u0 (FStar.Dyn.Mkvalue_type_bundle @x1 @x2) FStar.Dyn.value_type_bundle))
    :pattern ((HasTypeFuel @u0 (FStar.Dyn.Mkvalue_type_bundle @x1 @x2) FStar.Dyn.value_type_bundle))
    :qid data_typing_intro_FStar.Dyn.Mkvalue_type_bundle@tok))
  :named data_typing_intro_FStar.Dyn.Mkvalue_type_bundle@tok))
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
; inversion axiom
;;; Fact-ids: Name FStar.Dyn.value_type_bundle; Namespace FStar.Dyn; Name FStar.Dyn.Mkvalue_type_bundle; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(25,10-25,27); use=FStar.Dyn.fst(25,10-25,27)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Dyn.value_type_bundle)
     (is-FStar.Dyn.Mkvalue_type_bundle @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Dyn.value_type_bundle))
    :qid fuel_guarded_inversion_FStar.Dyn.value_type_bundle))
  :named fuel_guarded_inversion_FStar.Dyn.value_type_bundle))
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
;;; Fact-ids: Name FStar.Dyn.value_type_bundle; Namespace FStar.Dyn; Name FStar.Dyn.Mkvalue_type_bundle; Namespace FStar.Dyn
(assert
 (! (HasType FStar.Dyn.value_type_bundle (Tm_type (U_succ U_zero)))
  :named kinding_FStar.Dyn.value_type_bundle@tok))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Dyn.raw_dyn; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(27,36-27,92); use=FStar.Dyn.fst(27,36-27,92)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Dyn.fst(27,36-27,92); use=FStar.Dyn.fst(27,36-27,92)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_f947ad0f1c9f53a4a424768da6a72eba @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_f947ad0f1c9f53a4a424768da6a72eba @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_f947ad0f1c9f53a4a424768da6a72eba.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_f947ad0f1c9f53a4a424768da6a72eba))
  :named non_total_function_typing_Non_total_Tm_arrow_f947ad0f1c9f53a4a424768da6a72eba))
; Projector equation
;;; Fact-ids: Name FStar.Dyn.__proj__Mkvalue_type_bundle__item__t; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(25,32-25,33); use=FStar.Dyn.fst(25,32-25,33)
  (forall ((@x0 Term))
   (! (= (FStar.Dyn.__proj__Mkvalue_type_bundle__item__t @x0) (FStar.Dyn.Mkvalue_type_bundle_@t @x0))
    :pattern ((FStar.Dyn.__proj__Mkvalue_type_bundle__item__t @x0))
    :qid proj_equation_FStar.Dyn.Mkvalue_type_bundle_@t))
  :named proj_equation_FStar.Dyn.Mkvalue_type_bundle_@t))
; Projection inverse
;;; Fact-ids: Name FStar.Dyn.value_type_bundle; Namespace FStar.Dyn; Name FStar.Dyn.Mkvalue_type_bundle; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(25,10-25,27); use=FStar.Dyn.fst(25,10-25,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Dyn.Mkvalue_type_bundle_@t (FStar.Dyn.Mkvalue_type_bundle @x0 @x1)) @x0)
    :pattern ((FStar.Dyn.Mkvalue_type_bundle @x0 @x1))
    :qid projection_inverse_FStar.Dyn.Mkvalue_type_bundle_@t))
  :named projection_inverse_FStar.Dyn.Mkvalue_type_bundle_@t))
; Projection inverse
;;; Fact-ids: Name FStar.Dyn.value_type_bundle; Namespace FStar.Dyn; Name FStar.Dyn.Mkvalue_type_bundle; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(25,10-25,27); use=FStar.Dyn.fst(25,10-25,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Dyn.Mkvalue_type_bundle_@x (FStar.Dyn.Mkvalue_type_bundle @x0 @x1)) @x1)
    :pattern ((FStar.Dyn.Mkvalue_type_bundle @x0 @x1))
    :qid projection_inverse_FStar.Dyn.Mkvalue_type_bundle_@x))
  :named projection_inverse_FStar.Dyn.Mkvalue_type_bundle_@x))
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
;;; Fact-ids: Name FStar.Dyn.value_type_bundle; Namespace FStar.Dyn; Name FStar.Dyn.Mkvalue_type_bundle; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(25,10-25,27); use=FStar.Dyn.fst(25,10-25,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Dyn.Mkvalue_type_bundle @x1 @x2) FStar.Dyn.value_type_bundle)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Dyn.Mkvalue_type_bundle @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Dyn.Mkvalue_type_bundle @x1 @x2)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Dyn.Mkvalue_type_bundle @x1 @x2) FStar.Dyn.value_type_bundle))
    :qid subterm_ordering_FStar.Dyn.Mkvalue_type_bundle))
  :named subterm_ordering_FStar.Dyn.Mkvalue_type_bundle))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Dyn.__proj__Mkvalue_type_bundle__item__t; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(25,32-25,33); use=FStar.Dyn.fst(25,32-25,33)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Dyn.value_type_bundle)
     (HasType (FStar.Dyn.__proj__Mkvalue_type_bundle__item__t @x0) (Tm_type U_zero)))
    :pattern ((FStar.Dyn.__proj__Mkvalue_type_bundle__item__t @x0))
    :qid typing_FStar.Dyn.__proj__Mkvalue_type_bundle__item__t))
  :named typing_FStar.Dyn.__proj__Mkvalue_type_bundle__item__t))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(27,77-28,18); use=FStar.Dyn.fst(28,47-28,94)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Dyn.fst(27,77-28,18); use=FStar.Dyn.fst(28,47-28,94)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd))
  :named non_total_function_typing_Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd))
(declare-fun Tm_refine_ed1999196e4f8195af7ba6af3d817708 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(27,47-27,92); use=FStar.Dyn.fst(28,62-28,94)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_ed1999196e4f8195af7ba6af3d817708 @u0 @x1) (Tm_type (U_succ U_zero)))
    :pattern
     ((HasType (Tm_refine_ed1999196e4f8195af7ba6af3d817708 @u0 @x1) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_ed1999196e4f8195af7ba6af3d817708))
  :named refinement_kinding_Tm_refine_ed1999196e4f8195af7ba6af3d817708))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(27,47-27,92); use=FStar.Dyn.fst(28,62-28,94)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ed1999196e4f8195af7ba6af3d817708 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 FStar.Dyn.value_type_bundle)
      ;; def=FStar.Dyn.fst(27,69-27,90); use=FStar.Dyn.fst(28,62-28,94)
      (=
       (FStar.Dyn.__proj__Mkvalue_type_bundle__item__t @x1)
       (Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ed1999196e4f8195af7ba6af3d817708 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_ed1999196e4f8195af7ba6af3d817708))
  :named refinement_interpretation_Tm_refine_ed1999196e4f8195af7ba6af3d817708))
; haseq for Tm_refine_ed1999196e4f8195af7ba6af3d817708
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(27,47-27,92); use=FStar.Dyn.fst(28,62-28,94)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_ed1999196e4f8195af7ba6af3d817708 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ U_zero) FStar.Dyn.value_type_bundle)))
    :pattern
     ((Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_ed1999196e4f8195af7ba6af3d817708 @u0 @x1))))
    :qid haseqTm_refine_ed1999196e4f8195af7ba6af3d817708))
  :named haseqTm_refine_ed1999196e4f8195af7ba6af3d817708))

; Imprecise function encoding
(declare-fun Tm_abs_FStar.Dyn_168 (Term Term) Term)



; Encoding query formula : forall (t: Type) (x: t).
;   (* - Could not prove post-condition *)
;   forall (_: Prims.unit).
;     (* - Could not prove post-condition *)
;     forall (p:
;       Prims.pure_post (b:
;           FStar.Dyn.value_type_bundle{b.t == (_: Prims.unit -> FStar.Pervasives.Dv t)})).
;       (forall (any_result:
;           b: FStar.Dyn.value_type_bundle{b.t == (_: Prims.unit -> FStar.Pervasives.Dv t)}).
;           p any_result) ==>
;       (FStar.Dyn.Mkvalue_type_bundle (_: Prims.unit -> FStar.Pervasives.Dv t) (fun _ -> x)).t ==
;       (_: Prims.unit -> FStar.Pervasives.Dv t)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let to_raw_dyn’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 @x0))
      ;; def=FStar.Dyn.fst(28,51-28,96); use=FStar.Dyn.fst(28,51-28,96)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.unit)
         ;; def=FStar.Dyn.fst(28,51-28,96); use=FStar.Dyn.fst(28,51-28,96)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType
              @x3
              (Prims.pure_post (U_succ U_zero) (Tm_refine_ed1999196e4f8195af7ba6af3d817708 a @x0)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Dyn.fst(28,51-28,96)
             (forall ((@x4 Term))
              (! (implies
                (or label_1 (HasType @x4 (Tm_refine_ed1999196e4f8195af7ba6af3d817708 a @x0)))
                ;; def=Prims.fst(419,90-419,102); use=FStar.Dyn.fst(28,51-28,96)
                (Valid
                 ;; def=Prims.fst(419,90-419,102); use=FStar.Dyn.fst(28,51-28,96)
                 (ApplyTT @x3 @x4)))
               :pattern
                (;; def=Prims.fst(419,90-419,102); use=FStar.Dyn.fst(28,51-28,96)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=FStar.Dyn.fst(28,51-28,96)
                  (ApplyTT @x3 @x4)))
               :qid @query.3)))
            ;; def=FStar.Dyn.fst(27,69-27,90); use=FStar.Dyn.fst(28,62-28,94)
            (or
             label_2
             ;; def=FStar.Dyn.fst(27,69-27,90); use=FStar.Dyn.fst(28,62-28,94)
             (=
              (FStar.Dyn.__proj__Mkvalue_type_bundle__item__t
               (FStar.Dyn.Mkvalue_type_bundle
                (Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd @x0)
                (Tm_abs_FStar.Dyn_168 @x1 @x0)))
              (Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd @x0))))
           :qid @query.2)))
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

; QUERY ID: (FStar.Dyn.to_raw_dyn, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Dyn.dyn () Term)
(declare-fun FStar.Dyn.dyn_has_ty (Universe Term Term) Term)
(declare-fun FStar.Dyn.mkdyn_ (Universe Term Term) Term)
(declare-fun FStar.Dyn.raw_dyn (Universe Term) Term)
(declare-fun FStar.Dyn.to_raw_dyn (Universe Term Term) Term)
(declare-fun Non_total_Tm_arrow_53d4103178c37c62de66cd43ca744fe6 () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
; Imprecise function encoding
(declare-fun Tm_abs_FStar.Dyn_180 (Term Term) Term)
(declare-fun Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14 (Term Universe Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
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
; Equation for FStar.Dyn.dyn_has_ty
;;; Fact-ids: Name FStar.Dyn.dyn_has_ty; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(32,4-32,14); use=FStar.Dyn.fst(32,4-32,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Dyn.dyn_has_ty @u0 @x1 @x2)
     (Prims.l_Exists @u0 @x2 (Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14 @x2 @u0 @x1)))
    :pattern ((FStar.Dyn.dyn_has_ty @u0 @x1 @x2))
    :qid defn_equation_FStar.Dyn.dyn_has_ty))
  :named defn_equation_FStar.Dyn.dyn_has_ty))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Dyn.dyn
;;; Fact-ids: Name FStar.Dyn.dyn; Namespace FStar.Dyn
(assert
 (! (= FStar.Dyn.dyn Non_total_Tm_arrow_53d4103178c37c62de66cd43ca744fe6)
  :named equation_FStar.Dyn.dyn))
; Equation for FStar.Dyn.dyn_has_ty
;;; Fact-ids: Name FStar.Dyn.dyn_has_ty; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(32,4-32,14); use=FStar.Dyn.fst(32,4-32,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Dyn.dyn_has_ty @u0 @x1 @x2))
     ;; def=FStar.Dyn.fst(32,40-32,68); use=FStar.Dyn.fst(32,40-32,68)
     (exists ((@x3 Term))
      (! (and
        (HasType @x3 @x2)
        ;; def=FStar.Dyn.fst(32,55-32,68); use=FStar.Dyn.fst(32,55-32,68)
        (= @x1 (FStar.Dyn.mkdyn_ @u0 @x2 @x3)))
       :qid equation_FStar.Dyn.dyn_has_ty.1)))
    :pattern ((FStar.Dyn.dyn_has_ty @u0 @x1 @x2))
    :qid equation_FStar.Dyn.dyn_has_ty))
  :named equation_FStar.Dyn.dyn_has_ty))
; Equation for FStar.Dyn.mkdyn'
;;; Fact-ids: Name FStar.Dyn.mkdyn'; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(31,4-31,10); use=FStar.Dyn.fst(31,4-31,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Dyn.mkdyn_ @u0 @x1 @x2) (FStar.Dyn.to_raw_dyn @u0 @x1 @x2))
    :pattern ((FStar.Dyn.mkdyn_ @u0 @x1 @x2))
    :qid equation_FStar.Dyn.mkdyn_))
  :named equation_FStar.Dyn.mkdyn_))
; Equation for FStar.Dyn.raw_dyn
;;; Fact-ids: Name FStar.Dyn.raw_dyn; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(27,4-27,11); use=FStar.Dyn.fst(27,4-27,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Dyn.raw_dyn @u0 @x1) (Non_total_Tm_arrow_f947ad0f1c9f53a4a424768da6a72eba @x1))
    :pattern ((FStar.Dyn.raw_dyn @u0 @x1))
    :qid equation_FStar.Dyn.raw_dyn))
  :named equation_FStar.Dyn.raw_dyn))
; Equation for FStar.Dyn.to_raw_dyn
;;; Fact-ids: Name FStar.Dyn.to_raw_dyn; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(28,4-28,14); use=FStar.Dyn.fst(28,4-28,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Dyn.to_raw_dyn @u0 @x1 @x2) (Tm_abs_FStar.Dyn_180 @x1 @x2))
    :pattern ((FStar.Dyn.to_raw_dyn @u0 @x1 @x2))
    :qid equation_FStar.Dyn.to_raw_dyn))
  :named equation_FStar.Dyn.to_raw_dyn))
; function token typing
;;; Fact-ids: Name FStar.Dyn.dyn; Namespace FStar.Dyn
(assert
 (! (HasType FStar.Dyn.dyn (Tm_type U_zero)) :named function_token_typing_FStar.Dyn.dyn))
; interpretation_Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14
;;; Fact-ids: Name FStar.Dyn.dyn_has_ty; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(32,40-32,68); use=FStar.Dyn.fst(32,40-32,68)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14 @x1 @u2 @x3) @x0)
     (Prims.eq2 U_zero FStar.Dyn.dyn @x3 (FStar.Dyn.mkdyn_ @u2 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14))
  :named interpretation_Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Dyn.dyn_has_ty; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(32,40-32,68); use=FStar.Dyn.fst(32,40-32,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Exists @u0 @x1 (Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14 @x1 @u0 @x2)))
     ;; def=FStar.Dyn.fst(32,40-32,68); use=FStar.Dyn.fst(32,40-32,68)
     (exists ((@x3 Term))
      (! (and
        (HasType @x3 @x1)
        ;; def=FStar.Dyn.fst(32,55-32,68); use=FStar.Dyn.fst(32,55-32,68)
        (= @x2 (FStar.Dyn.mkdyn_ @u0 @x1 @x3)))
       :qid l_quant_interp_180eebe698bb5d7e434316d32e700e8d.1)))
    :pattern
     ((Valid (Prims.l_Exists @u0 @x1 (Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14 @x1 @u0 @x2))))
    :qid l_quant_interp_180eebe698bb5d7e434316d32e700e8d))
  :named l_quant_interp_180eebe698bb5d7e434316d32e700e8d))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Dyn.dyn; Namespace FStar.Dyn
(assert
 (! (HasType Non_total_Tm_arrow_53d4103178c37c62de66cd43ca744fe6 (Tm_type U_unknown))
  :named non_total_function_typing_Non_total_Tm_arrow_53d4103178c37c62de66cd43ca744fe6))
; free var typing
;;; Fact-ids: Name FStar.Dyn.dyn; Namespace FStar.Dyn
(assert
 (! (HasType FStar.Dyn.dyn (Tm_type U_zero)) :named typing_FStar.Dyn.dyn))
; free var typing
;;; Fact-ids: Name FStar.Dyn.dyn_has_ty; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(32,4-32,14); use=FStar.Dyn.fst(32,4-32,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 FStar.Dyn.dyn) (HasType @x2 (Tm_type @u0)))
     (HasType (FStar.Dyn.dyn_has_ty @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Dyn.dyn_has_ty @u0 @x1 @x2))
    :qid typing_FStar.Dyn.dyn_has_ty))
  :named typing_FStar.Dyn.dyn_has_ty))
; free var typing
;;; Fact-ids: Name FStar.Dyn.mkdyn'; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(31,4-31,10); use=FStar.Dyn.fst(31,4-31,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Dyn.mkdyn_ @u0 @x1 @x2) FStar.Dyn.dyn))
    :pattern ((FStar.Dyn.mkdyn_ @u0 @x1 @x2))
    :qid typing_FStar.Dyn.mkdyn_))
  :named typing_FStar.Dyn.mkdyn_))
; free var typing
;;; Fact-ids: Name FStar.Dyn.raw_dyn; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(27,4-27,11); use=FStar.Dyn.fst(27,4-27,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Dyn.raw_dyn @u0 @x1) (Tm_type U_zero)))
    :pattern ((FStar.Dyn.raw_dyn @u0 @x1))
    :qid typing_FStar.Dyn.raw_dyn))
  :named typing_FStar.Dyn.raw_dyn))
; free var typing
;;; Fact-ids: Name FStar.Dyn.to_raw_dyn; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(28,4-28,14); use=FStar.Dyn.fst(28,4-28,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Dyn.to_raw_dyn @u0 @x1 @x2) (FStar.Dyn.raw_dyn @u0 @x1)))
    :pattern ((FStar.Dyn.to_raw_dyn @u0 @x1 @x2))
    :qid typing_FStar.Dyn.to_raw_dyn))
  :named typing_FStar.Dyn.to_raw_dyn))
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
; typing_Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14
;;; Fact-ids: Name FStar.Dyn.dyn_has_ty; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(32,40-32,68); use=FStar.Dyn.fst(32,40-32,68)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14 @x0 @u1 @x2))
    :qid typing_Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14))
  :named typing_Tm_abs_ef9e3c70aba3c5418d8cb4258541bc14))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type) (x: t).
;   (* - Could not prove post-condition *) FStar.Dyn.dyn_has_ty (FStar.Dyn.mkdyn' x) t
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mkdyn’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 @x0))
      ;; def=FStar.Dyn.fsti(27,42-27,56); use=FStar.Dyn.fst(33,17-33,28)
      (or
       label_1
       ;; def=FStar.Dyn.fsti(27,42-27,56); use=FStar.Dyn.fst(33,17-33,28)
       (Valid
        ;; def=FStar.Dyn.fsti(27,42-27,56); use=FStar.Dyn.fst(33,17-33,28)
        (FStar.Dyn.dyn_has_ty a (FStar.Dyn.mkdyn_ a @x0 @x1) @x0))))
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

; QUERY ID: (FStar.Dyn.mkdyn, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.has_type (Universe Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.subtype_of (Universe Universe Term Term) Term)
(declare-fun Tm_abs_84ae287943d50d5ed920108e333b4a0d (Term Universe Universe Term) Term)
; Equation for Prims.subtype_of
;;; Fact-ids: Name Prims.subtype_of; Namespace Prims
(assert
 (! ;; def=Prims.fst(269,4-269,14); use=Prims.fst(269,4-269,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (Prims.subtype_of @u0 @u1 @x2 @x3)
     (Prims.l_Forall @u0 @x2 (Tm_abs_84ae287943d50d5ed920108e333b4a0d @x2 @u0 @u1 @x3)))
    :pattern ((Prims.subtype_of @u0 @u1 @x2 @x3))
    :qid defn_equation_Prims.subtype_of))
  :named defn_equation_Prims.subtype_of))
; Equation for Prims.subtype_of
;;; Fact-ids: Name Prims.subtype_of; Namespace Prims
(assert
 (! ;; def=Prims.fst(269,4-269,14); use=Prims.fst(269,4-269,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (Prims.subtype_of @u0 @u1 @x2 @x3))
     ;; def=Prims.fst(269,31-269,60); use=Prims.fst(269,31-269,60)
     (forall ((@x4 Term))
      (! (implies (HasType @x4 @x2) (HasType @x4 @x3)) :qid equation_Prims.subtype_of.1)))
    :pattern ((Prims.subtype_of @u0 @u1 @x2 @x3))
    :qid equation_Prims.subtype_of))
  :named equation_Prims.subtype_of))
; interpretation_Tm_abs_84ae287943d50d5ed920108e333b4a0d
;;; Fact-ids: Name Prims.subtype_of; Namespace Prims
(assert
 (! ;; def=Prims.fst(269,31-269,60); use=Prims.fst(269,31-269,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_84ae287943d50d5ed920108e333b4a0d @x1 @u2 @u3 @x4) @x0)
     (Prims.has_type @u2 @u3 @x1 @x0 @x4))
    :pattern ((ApplyTT (Tm_abs_84ae287943d50d5ed920108e333b4a0d @x1 @u2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_84ae287943d50d5ed920108e333b4a0d))
  :named interpretation_Tm_abs_84ae287943d50d5ed920108e333b4a0d))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Prims.subtype_of; Namespace Prims
(assert
 (! ;; def=Prims.fst(269,31-269,60); use=Prims.fst(269,31-269,60)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_84ae287943d50d5ed920108e333b4a0d @x1 @u0 @u2 @x3)))
     ;; def=Prims.fst(269,31-269,60); use=Prims.fst(269,31-269,60)
     (forall ((@x4 Term))
      (! (implies (HasType @x4 @x1) (HasType @x4 @x3))
       :qid l_quant_interp_53a920840602ccc5937e6479e18890e9.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_84ae287943d50d5ed920108e333b4a0d @x1 @u0 @u2 @x3))))
    :qid l_quant_interp_53a920840602ccc5937e6479e18890e9))
  :named l_quant_interp_53a920840602ccc5937e6479e18890e9))
; free var typing
;;; Fact-ids: Name Prims.has_type; Namespace Prims
(assert
 (! ;; def=Prims.fst(260,5-260,13); use=Prims.fst(260,5-260,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 @x2) (HasType @x4 (Tm_type @u1)))
     (HasType (Prims.has_type @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((Prims.has_type @u0 @u1 @x2 @x3 @x4))
    :qid typing_Prims.has_type))
  :named typing_Prims.has_type))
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
;;; Fact-ids: Name Prims.subtype_of; Namespace Prims
(assert
 (! ;; def=Prims.fst(269,4-269,14); use=Prims.fst(269,4-269,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType (Prims.subtype_of @u0 @u1 @x2 @x3) Prims.prop))
    :pattern ((Prims.subtype_of @u0 @u1 @x2 @x3))
    :qid typing_Prims.subtype_of))
  :named typing_Prims.subtype_of))
; typing_Tm_abs_84ae287943d50d5ed920108e333b4a0d
;;; Fact-ids: Name Prims.subtype_of; Namespace Prims
(assert
 (! ;; def=Prims.fst(269,31-269,60); use=Prims.fst(269,31-269,60)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_84ae287943d50d5ed920108e333b4a0d @x0 @u1 @u2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_84ae287943d50d5ed920108e333b4a0d @x0 @u1 @u2 @x3))
    :qid typing_Tm_abs_84ae287943d50d5ed920108e333b4a0d))
  :named typing_Tm_abs_84ae287943d50d5ed920108e333b4a0d))
(push) ;; push{1
; universe local constant
(declare-fun uu___21 () Universe)
; universe local constant
(declare-fun uu___22 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9bc001411f9dab221ee43bb9f34b86fb (Universe Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(35,22-35,50); use=FStar.Dyn.fst(35,22-35,50)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
  :named refinement_kinding_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(35,22-35,50); use=FStar.Dyn.fst(35,22-35,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u2 @u3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type @u2))
      ;; def=FStar.Dyn.fst(35,33-35,47); use=FStar.Dyn.fst(35,33-35,47)
      (Valid
       ;; def=FStar.Dyn.fst(35,33-35,47); use=FStar.Dyn.fst(35,33-35,47)
       (Prims.subtype_of @u3 @u2 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u2 @u3 @x4)))
    :qid refinement_interpretation_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
  :named refinement_interpretation_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
; haseq for Tm_refine_9bc001411f9dab221ee43bb9f34b86fb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(35,22-35,50); use=FStar.Dyn.fst(35,22-35,50)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2)))
     (Valid (Prims.hasEq (U_succ @u0) (Tm_type @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2))))
    :qid haseqTm_refine_9bc001411f9dab221ee43bb9f34b86fb))
  :named haseqTm_refine_9bc001411f9dab221ee43bb9f34b86fb))
; Encoding query formula : forall (s: Type) (t: Type{Prims.subtype_of s t}) (x: s).
;   (* - Could not prove post-condition *) Prims.has_type x t
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elim_subtype_of’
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
       (HasType @x0 (Tm_type uu___21))
       (HasType @x1 (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb uu___22 uu___21 @x0))
       (HasType @x2 @x0))
      ;; def=FStar.Dyn.fst(35,52-35,53); use=FStar.Dyn.fst(35,63-35,64)
      (or label_1 (HasType @x2 @x1)))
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

; QUERY ID: (FStar.Dyn.elim_subtype_of, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Dyn.__proj__Mkvalue_type_bundle__item__x (Term) Term)
(declare-fun FStar.Dyn.elim_subtype_of (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_757f84739b36593aa29d76c30bcd7e19 (Universe Term) Term)
(declare-fun Tm_refine_9bc001411f9dab221ee43bb9f34b86fb (Universe Universe Term) Term)
; Equation for FStar.Dyn.elim_subtype_of
;;; Fact-ids: Name FStar.Dyn.elim_subtype_of; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(35,4-35,19); use=FStar.Dyn.fst(35,4-35,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Dyn.elim_subtype_of @u0 @u1 @x2 @x3 @x4) @x4)
    :pattern ((FStar.Dyn.elim_subtype_of @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Dyn.elim_subtype_of))
  :named equation_FStar.Dyn.elim_subtype_of))
; haseq for Tm_refine_757f84739b36593aa29d76c30bcd7e19
;;; Fact-ids: Name FStar.Dyn.mkdyn; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fsti(27,34-27,58); use=FStar.Dyn.fst(33,4-33,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_757f84739b36593aa29d76c30bcd7e19 @u0 @x1)))
     (Valid (Prims.hasEq U_zero FStar.Dyn.dyn)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_757f84739b36593aa29d76c30bcd7e19 @u0 @x1))))
    :qid haseqTm_refine_757f84739b36593aa29d76c30bcd7e19))
  :named haseqTm_refine_757f84739b36593aa29d76c30bcd7e19))
; haseq for Tm_refine_9bc001411f9dab221ee43bb9f34b86fb
;;; Fact-ids: Name FStar.Dyn.elim_subtype_of; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(35,22-35,50); use=FStar.Dyn.fst(35,22-35,50)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2)))
     (Valid (Prims.hasEq (U_succ @u0) (Tm_type @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2))))
    :qid haseqTm_refine_9bc001411f9dab221ee43bb9f34b86fb))
  :named haseqTm_refine_9bc001411f9dab221ee43bb9f34b86fb))
; Projector equation
;;; Fact-ids: Name FStar.Dyn.__proj__Mkvalue_type_bundle__item__x; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(25,42-25,43); use=FStar.Dyn.fst(25,42-25,43)
  (forall ((@x0 Term))
   (! (= (FStar.Dyn.__proj__Mkvalue_type_bundle__item__x @x0) (FStar.Dyn.Mkvalue_type_bundle_@x @x0))
    :pattern ((FStar.Dyn.__proj__Mkvalue_type_bundle__item__x @x0))
    :qid proj_equation_FStar.Dyn.Mkvalue_type_bundle_@x))
  :named proj_equation_FStar.Dyn.Mkvalue_type_bundle_@x))
; refinement_interpretation
;;; Fact-ids: Name FStar.Dyn.mkdyn; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fsti(27,34-27,58); use=FStar.Dyn.fst(33,4-33,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_757f84739b36593aa29d76c30bcd7e19 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 FStar.Dyn.dyn)
      ;; def=FStar.Dyn.fsti(27,42-27,56); use=FStar.Dyn.fst(33,4-33,9)
      (Valid
       ;; def=FStar.Dyn.fsti(27,42-27,56); use=FStar.Dyn.fst(33,4-33,9)
       (FStar.Dyn.dyn_has_ty @u2 @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_757f84739b36593aa29d76c30bcd7e19 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_757f84739b36593aa29d76c30bcd7e19))
  :named refinement_interpretation_Tm_refine_757f84739b36593aa29d76c30bcd7e19))
; refinement_interpretation
;;; Fact-ids: Name FStar.Dyn.elim_subtype_of; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(35,22-35,50); use=FStar.Dyn.fst(35,22-35,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u2 @u3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type @u2))
      ;; def=FStar.Dyn.fst(35,33-35,47); use=FStar.Dyn.fst(35,33-35,47)
      (Valid
       ;; def=FStar.Dyn.fst(35,33-35,47); use=FStar.Dyn.fst(35,33-35,47)
       (Prims.subtype_of @u3 @u2 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u2 @u3 @x4)))
    :qid refinement_interpretation_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
  :named refinement_interpretation_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
; refinement kinding
;;; Fact-ids: Name FStar.Dyn.mkdyn; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fsti(27,34-27,58); use=FStar.Dyn.fst(33,4-33,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_757f84739b36593aa29d76c30bcd7e19 @u0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_757f84739b36593aa29d76c30bcd7e19 @u0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_757f84739b36593aa29d76c30bcd7e19))
  :named refinement_kinding_Tm_refine_757f84739b36593aa29d76c30bcd7e19))
; refinement kinding
;;; Fact-ids: Name FStar.Dyn.elim_subtype_of; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(35,22-35,50); use=FStar.Dyn.fst(35,22-35,50)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
  :named refinement_kinding_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
; free var typing
;;; Fact-ids: Name FStar.Dyn.__proj__Mkvalue_type_bundle__item__x; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(25,42-25,43); use=FStar.Dyn.fst(25,42-25,43)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Dyn.value_type_bundle)
     (HasType
      (FStar.Dyn.__proj__Mkvalue_type_bundle__item__x @x0)
      (FStar.Dyn.__proj__Mkvalue_type_bundle__item__t @x0)))
    :pattern ((FStar.Dyn.__proj__Mkvalue_type_bundle__item__x @x0))
    :qid typing_FStar.Dyn.__proj__Mkvalue_type_bundle__item__x))
  :named typing_FStar.Dyn.__proj__Mkvalue_type_bundle__item__x))
; free var typing
;;; Fact-ids: Name FStar.Dyn.elim_subtype_of; Namespace FStar.Dyn
(assert
 (! ;; def=FStar.Dyn.fst(35,4-35,19); use=FStar.Dyn.fst(35,4-35,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u1 @u0 @x2))
      (HasType @x4 @x2))
     (HasType (FStar.Dyn.elim_subtype_of @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Dyn.elim_subtype_of @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Dyn.elim_subtype_of))
  :named typing_FStar.Dyn.elim_subtype_of))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



(declare-fun Tm_refine_4e6db42a6b93f3eecd99f32e442f6b74 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(35,22-35,50); use=FStar.Dyn.fst(38,22-38,37)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_4e6db42a6b93f3eecd99f32e442f6b74 @u0 @x1) (Tm_type (U_succ U_zero)))
    :pattern
     ((HasType (Tm_refine_4e6db42a6b93f3eecd99f32e442f6b74 @u0 @x1) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_4e6db42a6b93f3eecd99f32e442f6b74))
  :named refinement_kinding_Tm_refine_4e6db42a6b93f3eecd99f32e442f6b74))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(35,22-35,50); use=FStar.Dyn.fst(38,22-38,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4e6db42a6b93f3eecd99f32e442f6b74 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      ;; def=FStar.Dyn.fst(35,33-35,47); use=FStar.Dyn.fst(38,22-38,37)
      (Valid
       ;; def=FStar.Dyn.fst(35,33-35,47); use=FStar.Dyn.fst(38,22-38,37)
       (Prims.subtype_of U_zero U_zero (Tm_refine_757f84739b36593aa29d76c30bcd7e19 @u2 @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4e6db42a6b93f3eecd99f32e442f6b74 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_4e6db42a6b93f3eecd99f32e442f6b74))
  :named refinement_interpretation_Tm_refine_4e6db42a6b93f3eecd99f32e442f6b74))
; haseq for Tm_refine_4e6db42a6b93f3eecd99f32e442f6b74
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(35,22-35,50); use=FStar.Dyn.fst(38,22-38,37)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_4e6db42a6b93f3eecd99f32e442f6b74 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
    :pattern
     ((Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_4e6db42a6b93f3eecd99f32e442f6b74 @u0 @x1))))
    :qid haseqTm_refine_4e6db42a6b93f3eecd99f32e442f6b74))
  :named haseqTm_refine_4e6db42a6b93f3eecd99f32e442f6b74))
(declare-fun Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(27,77-37,13); use=FStar.Dyn.fst(37,61-41,6)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Dyn.fst(27,77-37,13); use=FStar.Dyn.fst(37,61-41,6)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd))
  :named non_total_function_typing_Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd))
(declare-fun Tm_refine_ed1999196e4f8195af7ba6af3d817708 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(27,47-27,92); use=FStar.Dyn.fst(37,61-41,6)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_ed1999196e4f8195af7ba6af3d817708 @u0 @x1) (Tm_type (U_succ U_zero)))
    :pattern
     ((HasType (Tm_refine_ed1999196e4f8195af7ba6af3d817708 @u0 @x1) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_ed1999196e4f8195af7ba6af3d817708))
  :named refinement_kinding_Tm_refine_ed1999196e4f8195af7ba6af3d817708))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(27,47-27,92); use=FStar.Dyn.fst(37,61-41,6)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ed1999196e4f8195af7ba6af3d817708 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 FStar.Dyn.value_type_bundle)
      ;; def=FStar.Dyn.fst(27,69-27,90); use=FStar.Dyn.fst(37,61-41,6)
      (=
       (FStar.Dyn.__proj__Mkvalue_type_bundle__item__t @x1)
       (Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ed1999196e4f8195af7ba6af3d817708 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_ed1999196e4f8195af7ba6af3d817708))
  :named refinement_interpretation_Tm_refine_ed1999196e4f8195af7ba6af3d817708))
; haseq for Tm_refine_ed1999196e4f8195af7ba6af3d817708
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Dyn.fst(27,47-27,92); use=FStar.Dyn.fst(37,61-41,6)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_ed1999196e4f8195af7ba6af3d817708 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ U_zero) FStar.Dyn.value_type_bundle)))
    :pattern
     ((Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_ed1999196e4f8195af7ba6af3d817708 @u0 @x1))))
    :qid haseqTm_refine_ed1999196e4f8195af7ba6af3d817708))
  :named haseqTm_refine_ed1999196e4f8195af7ba6af3d817708))


; Encoding query formula : forall (t: Type) (y: FStar.Dyn.dyn{FStar.Dyn.dyn_has_ty y t}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post t).
;     (forall (any_result: t). p any_result) ==>
;     Prims.subtype_of (y: FStar.Dyn.dyn{FStar.Dyn.dyn_has_ty y t}) (FStar.Dyn.raw_dyn t) /\
;     (forall (return_val: t: Type0{Prims.subtype_of (y: FStar.Dyn.dyn{FStar.Dyn.dyn_has_ty y t}) t}).
;         return_val == FStar.Dyn.raw_dyn t ==>
;         (forall (any_result: FStar.Dyn.raw_dyn t).
;             FStar.Dyn.elim_subtype_of (y: FStar.Dyn.dyn{FStar.Dyn.dyn_has_ty y t})
;               (FStar.Dyn.raw_dyn t)
;               y ==
;             any_result ==>
;             (forall (any_result:
;                 b: FStar.Dyn.value_type_bundle{b.t == (_: Prims.unit -> FStar.Pervasives.Dv t)}).
;                 Prims.has_type any_result.x (_: Prims.unit -> FStar.Pervasives.Dv t))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let undyn’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Tm_refine_757f84739b36593aa29d76c30bcd7e19 a @x0)))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post a @x0))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
          (forall ((@x3 Term))
           (! (implies
             (or label_1 (HasType @x3 @x0))
             ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Dyn.fst(37,61-41,6)
         (and
          ;; def=FStar.Dyn.fst(35,33-35,47); use=FStar.Dyn.fst(38,10-38,19)
          (or
           label_2
           ;; def=FStar.Dyn.fst(35,33-35,47); use=FStar.Dyn.fst(38,10-38,19)
           (Valid
            ;; def=FStar.Dyn.fst(35,33-35,47); use=FStar.Dyn.fst(38,10-38,19)
            (Prims.subtype_of
             U_zero
             U_zero
             (Tm_refine_757f84739b36593aa29d76c30bcd7e19 a @x0)
             (FStar.Dyn.raw_dyn a @x0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Dyn.fst(37,61-41,6)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Tm_refine_4e6db42a6b93f3eecd99f32e442f6b74 a @x0))
              ;; def=Prims.fst(322,26-322,41); use=FStar.Dyn.fst(37,61-41,6)
              (= @x3 (FStar.Dyn.raw_dyn a @x0)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Dyn.fst(37,61-41,6)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.Dyn.raw_dyn a @x0))
                 ;; def=FStar.Dyn.fst(38,6-38,43); use=FStar.Dyn.fst(38,6-38,43)
                 (=
                  (FStar.Dyn.elim_subtype_of
                   U_zero
                   U_zero
                   (Tm_refine_757f84739b36593aa29d76c30bcd7e19 a @x0)
                   (FStar.Dyn.raw_dyn a @x0)
                   @x1)
                  @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Dyn.fst(37,61-41,6)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 (Tm_refine_ed1999196e4f8195af7ba6af3d817708 a @x0))
                   ;; def=FStar.Dyn.fst(40,25-40,28); use=FStar.Dyn.fst(40,25-40,28)
                   (or
                    label_3
                    (HasType
                     (FStar.Dyn.__proj__Mkvalue_type_bundle__item__x @x5)
                     (Non_total_Tm_arrow_6165718c697b26b17cc0fbed76be5efd @x0))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Dyn.undyn, 1)
; STATUS: unsat
