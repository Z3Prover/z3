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

(declare-fun FStar.FiniteSet.Base.has_elements (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.set (Term) Term)
(declare-fun FStar.FunctionalExtensionality.feq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.is_restricted (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.restricted_t (Universe Universe Term Term) Term)
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.mem (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.mem.fuel_instrumented (Fuel Term Term Term) Term)
; Constructor
(declare-fun Prims.Cons (Universe Term Term Term) Term)
; Projector
(declare-fun Prims.Cons_@0 (Term) Universe)
; Projector
(declare-fun Prims.Cons_@a (Term) Term)
; Projector
(declare-fun Prims.Cons_@hd (Term) Term)
; Projector
(declare-fun Prims.Cons_@tl (Term) Term)
; Constructor
(declare-fun Prims.Nil (Universe Term) Term)
; Projector
(declare-fun Prims.Nil_@0 (Term) Universe)
; Projector
(declare-fun Prims.Nil_@a (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 (Term) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19 (Term Term Term) Term)
; _: a -> Type0
(declare-fun Tm_arrow_0553650af713612dba0a4f43354e9231 (Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: a -> Prims.prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_93385fd564e93508d7fc4407b96209d3 (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-Prims.Cons ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 346)
  (=
   __@x0
   (Prims.Cons
    (Prims.Cons_@0 __@x0)
    (Prims.Cons_@a __@x0)
    (Prims.Cons_@hd __@x0)
    (Prims.Cons_@tl __@x0)))))
; Discriminator definition
(define-fun is-Prims.Nil ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 341) (= __@x0 (Prims.Nil (Prims.Nil_@0 __@x0) (Prims.Nil_@a __@x0)))))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.mem @x0 @x1 @x2)
     (FStar.List.Tot.Base.mem.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.mem @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.List.Tot.Base.mem.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.mem.fuel_instrumented))
; interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231
;;; Fact-ids: Name FStar.FiniteSet.Base.has_elements; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(42,19-42,20); use=FStar.FiniteSet.Base.fst(42,34-42,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0553650af713612dba0a4f43354e9231 @x1))
     (and
      ;; def=FStar.FiniteSet.Base.fst(42,19-42,20); use=FStar.FiniteSet.Base.fst(42,34-42,39)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0553650af713612dba0a4f43354e9231 @x1)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231))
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
; interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.List.Tot.Base.list_ref; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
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
; Assumption: Prims.list__uu___haseq
;;; Fact-ids: Name Prims.list__uu___haseq; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (Prims.list @u0 @x1)))
      :qid assumption_Prims.list__uu___haseq.1))
    :qid assumption_Prims.list__uu___haseq))
  :named assumption_Prims.list__uu___haseq))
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
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 346 (Term_constr_id (Prims.Cons @u0 @x1 @x2 @x3)))
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid constructor_distinct_Prims.Cons))
  :named constructor_distinct_Prims.Cons))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 341 (Term_constr_id (Prims.Nil @u0 @x1)))
    :pattern ((Prims.Nil @u0 @x1))
    :qid constructor_distinct_Prims.Nil))
  :named constructor_distinct_Prims.Nil))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 334 (Term_constr_id (Prims.list @u0 @x1)))
    :pattern ((Prims.list @u0 @x1))
    :qid constructor_distinct_Prims.list))
  :named constructor_distinct_Prims.list))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x5)
      (HasTypeFuel @u0 @x4 (Prims.list @u1 @x5))))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5)))
    :qid data_elim_Prims.Cons))
  :named data_elim_Prims.Cons))
; data constructor typing elim
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Nil @u1 @x2) (Prims.list @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Nil @u1 @x2) (Prims.list @u1 @x3)))
    :qid data_elim_Prims.Nil))
  :named data_elim_Prims.Nil))
; data constructor typing intro
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Prims.list @u1 @x2)))
     (HasTypeFuel @u0 (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x2)))
    :qid data_typing_intro_Prims.Cons@tok))
  :named data_typing_intro_Prims.Cons@tok))
; data constructor typing intro
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel @u0 (Prims.Nil @u1 @x2) (Prims.list @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (Prims.Nil @u1 @x2) (Prims.list @u1 @x2)))
    :qid data_typing_intro_Prims.Nil@tok))
  :named data_typing_intro_Prims.Nil@tok))
; Equation for FStar.FiniteSet.Base.has_elements
;;; Fact-ids: Name FStar.FiniteSet.Base.has_elements; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(42,4-42,16); use=FStar.FiniteSet.Base.fst(42,4-42,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.has_elements @x0 @x1 @x2)
     (Prims.l_Forall U_zero @x0 (Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19 @x0 @x1 @x2)))
    :pattern ((FStar.FiniteSet.Base.has_elements @x0 @x1 @x2))
    :qid defn_equation_FStar.FiniteSet.Base.has_elements))
  :named defn_equation_FStar.FiniteSet.Base.has_elements))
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
; Equation for FStar.FiniteSet.Base.has_elements
;;; Fact-ids: Name FStar.FiniteSet.Base.has_elements; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(42,4-42,16); use=FStar.FiniteSet.Base.fst(42,4-42,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.FiniteSet.Base.has_elements @x0 @x1 @x2))
     ;; def=FStar.FiniteSet.Base.fst(43,2-43,33); use=FStar.FiniteSet.Base.fst(43,2-43,33)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x0)
        ;; def=FStar.FiniteSet.Base.fst(43,12-43,33); use=FStar.FiniteSet.Base.fst(43,12-43,33)
        (= (ApplyTT @x1 @x3) (FStar.List.Tot.Base.mem @x0 @x3 @x2)))
       :qid equation_FStar.FiniteSet.Base.has_elements.1)))
    :pattern ((FStar.FiniteSet.Base.has_elements @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.has_elements))
  :named equation_FStar.FiniteSet.Base.has_elements))
; Equation for FStar.FiniteSet.Base.set
;;; Fact-ids: Name FStar.FiniteSet.Base.set; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(46,5-46,8); use=FStar.FiniteSet.Base.fst(46,5-46,8)
  (forall ((@x0 Term))
   (! (= (FStar.FiniteSet.Base.set @x0) (Tm_refine_93385fd564e93508d7fc4407b96209d3 @x0))
    :pattern ((FStar.FiniteSet.Base.set @x0))
    :qid equation_FStar.FiniteSet.Base.set))
  :named equation_FStar.FiniteSet.Base.set))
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
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.mem
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 (Prims.list U_zero @x1)))
     (=
      (FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxBool false)
        (ite
         (is-Prims.Cons @lb4)
         (let ((@lb5 (Prims.op_Equality @x1 (Prims.Cons_@hd @lb4) @x2)))
          (ite
           (= @lb5 (BoxBool true))
           (BoxBool true)
           (FStar.List.Tot.Base.mem.fuel_instrumented @u0 @x1 @x2 (Prims.Cons_@tl @lb4))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.mem.fuel_instrumented))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
; inversion axiom
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (Prims.list @u2 @x3))
     (or
      (and (is-Prims.Nil @x1) (= @u2 (Prims.Nil_@0 @x1)) (= @x3 (Prims.Nil_@a @x1)))
      (and (is-Prims.Cons @x1) (= @u2 (Prims.Cons_@0 @x1)) (= @x3 (Prims.Cons_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (Prims.list @u2 @x3)))
    :qid fuel_guarded_inversion_Prims.list))
  :named fuel_guarded_inversion_Prims.list))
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
; haseq for Tm_refine_93385fd564e93508d7fc4407b96209d3
;;; Fact-ids: Name FStar.FiniteSet.Base.set; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(46,23-46,69); use=FStar.FiniteSet.Base.fst(46,23-46,69)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_93385fd564e93508d7fc4407b96209d3 @x0)))
     (Valid
      (Prims.hasEq
       (U_max U_zero U_zero)
       (FStar.FunctionalExtensionality.restricted_t
        U_zero
        U_zero
        @x0
        (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)))))
    :pattern
     ((Valid (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_93385fd564e93508d7fc4407b96209d3 @x0))))
    :qid haseqTm_refine_93385fd564e93508d7fc4407b96209d3))
  :named haseqTm_refine_93385fd564e93508d7fc4407b96209d3))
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
; interpretation_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6
;;; Fact-ids: Name FStar.FiniteSet.Base.has_elements; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=FStar.FiniteSet.Base.fst(42,36-42,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x1) @x0) Prims.bool)
    :pattern ((ApplyTT (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x1) @x0))
    :qid interpretation_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
  :named interpretation_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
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
; interpretation_Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19
;;; Fact-ids: Name FStar.FiniteSet.Base.has_elements; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(43,2-43,33); use=FStar.FiniteSet.Base.fst(43,2-43,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19 @x1 @x2 @x3) @x0)
     (Prims.eq2 U_zero Prims.bool (ApplyTT @x2 @x0) (FStar.List.Tot.Base.mem @x1 @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19))
  :named interpretation_Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19))
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (and
   ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (Prims.list@tok @u0)) :pattern ((Prims.list@tok @u0)) :qid kinding_Prims.list@tok))
   ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.list @u0 @x1) (Tm_type @u0)))
     :pattern ((Prims.list @u0 @x1))
     :qid kinding_Prims.list@tok.1)))
  :named kinding_Prims.list@tok))
; kinding_Tm_arrow_0553650af713612dba0a4f43354e9231
;;; Fact-ids: Name FStar.FiniteSet.Base.has_elements; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(42,19-42,20); use=FStar.FiniteSet.Base.fst(42,34-42,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_0553650af713612dba0a4f43354e9231 @x0) (Tm_type (U_succ U_zero)))
    :pattern ((HasType (Tm_arrow_0553650af713612dba0a4f43354e9231 @x0) (Tm_type (U_succ U_zero))))
    :qid kinding_Tm_arrow_0553650af713612dba0a4f43354e9231))
  :named kinding_Tm_arrow_0553650af713612dba0a4f43354e9231))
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
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.List.Tot.Base.list_ref; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.has_elements; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(43,2-43,33); use=FStar.FiniteSet.Base.fst(43,2-43,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19 @x0 @x1 @x2)))
     ;; def=FStar.FiniteSet.Base.fst(43,2-43,33); use=FStar.FiniteSet.Base.fst(43,2-43,33)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x0)
        ;; def=FStar.FiniteSet.Base.fst(43,12-43,33); use=FStar.FiniteSet.Base.fst(43,12-43,33)
        (= (ApplyTT @x1 @x3) (FStar.List.Tot.Base.mem @x0 @x3 @x2)))
       :qid l_quant_interp_b16d7ea9130567645f9acf6f54b0ad6a.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19 @x0 @x1 @x2))))
    :qid l_quant_interp_b16d7ea9130567645f9acf6f54b0ad6a))
  :named l_quant_interp_b16d7ea9130567645f9acf6f54b0ad6a))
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
; Lemma: FStar.Ghost.hide_reveal
;;; Fact-ids: Name FStar.Ghost.hide_reveal; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     ;; def=FStar.Ghost.fsti(58,21-58,43); use=FStar.Ghost.fsti(58,21-58,43)
     (= (FStar.Ghost.hide @u0 @x1 (FStar.Ghost.reveal @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.hide_reveal))
  :named lemma_FStar.Ghost.hide_reveal))
; Lemma: FStar.Ghost.reveal_hide
;;; Fact-ids: Name FStar.Ghost.reveal_hide; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     ;; def=FStar.Ghost.fsti(60,51-60,73); use=FStar.Ghost.fsti(60,51-60,73)
     (= (FStar.Ghost.reveal @u0 @x1 (FStar.Ghost.hide @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.reveal_hide))
  :named lemma_FStar.Ghost.reveal_hide))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@0 (Prims.Cons @u0 @x1 @x2 @x3)) @u0)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@0))
  :named projection_inverse_Prims.Cons_@0))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@a (Prims.Cons @u0 @x1 @x2 @x3)) @x1)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@a))
  :named projection_inverse_Prims.Cons_@a))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@hd (Prims.Cons @u0 @x1 @x2 @x3)) @x2)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@hd))
  :named projection_inverse_Prims.Cons_@hd))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@tl (Prims.Cons @u0 @x1 @x2 @x3)) @x3)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@tl))
  :named projection_inverse_Prims.Cons_@tl))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.Nil_@0 (Prims.Nil @u0 @x1)) @u0)
    :pattern ((Prims.Nil @u0 @x1))
    :qid projection_inverse_Prims.Nil_@0))
  :named projection_inverse_Prims.Nil_@0))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.Nil_@a (Prims.Nil @u0 @x1)) @x1)
    :pattern ((Prims.Nil @u0 @x1))
    :qid projection_inverse_Prims.Nil_@a))
  :named projection_inverse_Prims.Nil_@a))
; refinement_interpretation
;;; Fact-ids: Name FStar.FiniteSet.Base.set; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(46,23-46,69); use=FStar.FiniteSet.Base.fst(46,23-46,69)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_93385fd564e93508d7fc4407b96209d3 @x2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.FunctionalExtensionality.restricted_t
        U_zero
        U_zero
        @x2
        (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)))
      ;; def=FStar.FiniteSet.Base.fst(46,38-46,68); use=FStar.FiniteSet.Base.fst(46,38-46,68)
      (exists ((@x3 Term))
       (! (and
         (HasType @x3 (Prims.list U_zero @x2))
         ;; def=FStar.FiniteSet.Base.fst(46,49-46,68); use=FStar.FiniteSet.Base.fst(46,49-46,68)
         (Valid
          ;; def=FStar.FiniteSet.Base.fst(46,49-46,68); use=FStar.FiniteSet.Base.fst(46,49-46,68)
          (FStar.FiniteSet.Base.has_elements @x2 @x1 @x3)))
        :qid refinement_interpretation_Tm_refine_93385fd564e93508d7fc4407b96209d3.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_93385fd564e93508d7fc4407b96209d3 @x2)))
    :qid refinement_interpretation_Tm_refine_93385fd564e93508d7fc4407b96209d3))
  :named refinement_interpretation_Tm_refine_93385fd564e93508d7fc4407b96209d3))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.set; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(46,23-46,69); use=FStar.FiniteSet.Base.fst(46,23-46,69)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_93385fd564e93508d7fc4407b96209d3 @x0) (Tm_type (U_max U_zero U_zero)))
    :pattern
     ((HasType (Tm_refine_93385fd564e93508d7fc4407b96209d3 @x0) (Tm_type (U_max U_zero U_zero))))
    :qid refinement_kinding_Tm_refine_93385fd564e93508d7fc4407b96209d3))
  :named refinement_kinding_Tm_refine_93385fd564e93508d7fc4407b96209d3))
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
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5))
     (and
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (Prims.Cons @u1 @x2 @x3 @x4)))
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x4 (Prims.Cons @u1 @x2 @x3 @x4)))))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5)))
    :qid subterm_ordering_Prims.Cons))
  :named subterm_ordering_Prims.Cons))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 (Prims.list U_zero @x1)))
     (HasType (FStar.List.Tot.Base.mem.fuel_instrumented @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
; name-token correspondence
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (Prims.list@tok @u0) @x1) (Prims.list @u0 @x1))
    :pattern ((ApplyTT (Prims.list@tok @u0) @x1))
    :pattern ((Prims.list @u0 @x1))
    :qid token_correspondence_Prims.list@tok))
  :named token_correspondence_Prims.list@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.has_elements; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(42,4-42,16); use=FStar.FiniteSet.Base.fst(42,4-42,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType
       @x1
       (FStar.FunctionalExtensionality.restricted_t
        U_zero
        U_zero
        @x0
        (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)))
      (HasType @x2 (Prims.list U_zero @x0)))
     (HasType (FStar.FiniteSet.Base.has_elements @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.FiniteSet.Base.has_elements @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.has_elements))
  :named typing_FStar.FiniteSet.Base.has_elements))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.set; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(46,5-46,8); use=FStar.FiniteSet.Base.fst(46,5-46,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.FiniteSet.Base.set @x0) (Tm_type U_zero)))
    :pattern ((FStar.FiniteSet.Base.set @x0))
    :qid typing_FStar.FiniteSet.Base.set))
  :named typing_FStar.FiniteSet.Base.set))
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
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Ghost.erased @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid typing_FStar.Ghost.erased))
  :named typing_FStar.Ghost.erased))
; free var typing
;;; Fact-ids: Name FStar.Ghost.hide; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(55,4-55,8); use=FStar.Ghost.fsti(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Ghost.hide @u0 @x1 @x2) (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid typing_FStar.Ghost.hide))
  :named typing_FStar.Ghost.hide))
; free var typing
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(53,4-53,10); use=FStar.Ghost.fsti(53,4-53,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     (HasType (FStar.Ghost.reveal @u0 @x1 @x2) @x1))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid typing_FStar.Ghost.reveal))
  :named typing_FStar.Ghost.reveal))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (Prims.list U_zero @x0)))
     (HasType (FStar.List.Tot.Base.mem @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.List.Tot.Base.mem @x0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.mem))
  :named typing_FStar.List.Tot.Base.mem))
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
; typing_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6
;;; Fact-ids: Name FStar.FiniteSet.Base.has_elements; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=FStar.FiniteSet.Base.fst(42,36-42,39)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
     (Tm_arrow_0553650af713612dba0a4f43354e9231 @x0))
    :pattern ((Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0))
    :qid typing_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
  :named typing_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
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
; typing_Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19
;;; Fact-ids: Name FStar.FiniteSet.Base.has_elements; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(43,2-43,33); use=FStar.FiniteSet.Base.fst(43,2-43,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19 @x0 @x1 @x2))
    :qid typing_Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19))
  :named typing_Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19))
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




; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.FunctionalExtensionality.restricted_t a (fun _ -> Prims.bool))
;   (xs: FStar.Ghost.erased (Prims.list a)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.FiniteSet.Base.set a)).
;     FStar.FiniteSet.Base.has_elements f xs /\
;     (forall (pure_result: FStar.FiniteSet.Base.set a). p pure_result) ==>
;     (forall (any_result: Prims.list a).
;         xs == any_result ==>
;         FStar.FiniteSet.Base.has_elements f xs /\
;         (forall (pure_result: Prims.unit).
;             (exists (x: Prims.list a). FStar.FiniteSet.Base.has_elements f x) ==>
;             (exists (xs: Prims.list a). FStar.FiniteSet.Base.has_elements f xs) /\
;             (forall (any_result:
;                 FStar.FunctionalExtensionality.restricted_t a (fun _ -> Prims.bool)).
;                 any_result == f ==>
;                 (forall (return_val: FStar.FiniteSet.Base.set a).
;                     return_val == any_result ==> p return_val))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intro_set’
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
       (HasType
        @x1
        (FStar.FunctionalExtensionality.restricted_t
         U_zero
         U_zero
         @x0
         (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero (FStar.FiniteSet.Base.set @x0)))
          ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(74,2-75,3)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(74,2-75,3)
           (FStar.FiniteSet.Base.has_elements
            @x0
            @x1
            (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(74,2-75,3)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 (FStar.FiniteSet.Base.set @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(74,2-75,3)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(74,2-75,3)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(74,2-75,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(74,2-75,3)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(74,2-75,3)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.list U_zero @x0))
             ;; def=FStar.Classical.fsti(310,46-310,53); use=FStar.FiniteSet.Base.fst(74,2-75,3)
             (= (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2) @x4))
            ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(74,12-74,24)
            (and
             ;; def=FStar.FiniteSet.Base.fst(74,36-74,55); use=FStar.FiniteSet.Base.fst(74,12-74,24)
             (or
              label_2
              ;; def=FStar.FiniteSet.Base.fst(74,36-74,55); use=FStar.FiniteSet.Base.fst(74,12-74,24)
              (Valid
               ;; def=FStar.FiniteSet.Base.fst(74,36-74,55); use=FStar.FiniteSet.Base.fst(74,12-74,24)
               (FStar.FiniteSet.Base.has_elements
                @x0
                @x1
                (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2))))
             ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(74,12-74,24)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.unit)
                 ;; def=FStar.Classical.fsti(311,44-311,64); use=FStar.FiniteSet.Base.fst(74,12-74,24)
                 (exists ((@x6 Term))
                  (! (and
                    (HasType @x6 (Prims.list U_zero @x0))
                    ;; def=FStar.FiniteSet.Base.fst(74,36-74,55); use=FStar.FiniteSet.Base.fst(74,12-74,24)
                    (Valid
                     ;; def=FStar.FiniteSet.Base.fst(74,36-74,55); use=FStar.FiniteSet.Base.fst(74,12-74,24)
                     (FStar.FiniteSet.Base.has_elements @x0 @x1 @x6)))
                   :qid @query.5)))
                ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(74,2-75,3)
                (and
                 ;; def=FStar.FiniteSet.Base.fst(46,38-46,68); use=FStar.FiniteSet.Base.fst(75,2-75,3)
                 (or
                  label_3
                  ;; def=FStar.FiniteSet.Base.fst(46,38-46,68); use=FStar.FiniteSet.Base.fst(75,2-75,3)
                  (exists ((@x6 Term))
                   (! (and
                     (HasType @x6 (Prims.list U_zero @x0))
                     ;; def=FStar.FiniteSet.Base.fst(46,49-46,68); use=FStar.FiniteSet.Base.fst(75,2-75,3)
                     (Valid
                      ;; def=FStar.FiniteSet.Base.fst(46,49-46,68); use=FStar.FiniteSet.Base.fst(75,2-75,3)
                      (FStar.FiniteSet.Base.has_elements @x0 @x1 @x6)))
                    :qid @query.6)))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(74,2-75,3)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType
                      @x6
                      (FStar.FunctionalExtensionality.restricted_t
                       U_zero
                       U_zero
                       @x0
                       (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)))
                     ;; def=FStar.FiniteSet.Base.fst(71,7-75,3); use=FStar.FiniteSet.Base.fst(74,2-75,3)
                     (= @x6 @x1))
                    ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 (FStar.FiniteSet.Base.set @x0))
                        ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                        (= @x7 @x6))
                       ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                       (Valid
                        ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                        (ApplyTT @x3 @x7)))
                      :qid @query.8)))
                   :qid @query.7))))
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

; QUERY ID: (FStar.FiniteSet.Base.intro_set, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: a -> Prims.bool
(declare-fun Tm_arrow_84543425b818e2d10a976186b8e8c250 (Term) Term)
; interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: Name FStar.List.Tot.Base.list_refb; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: Name FStar.List.Tot.Base.list_refb; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
(push) ;; push{1
(declare-fun label_1 () Bool)



(declare-fun Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa (Term) Term)
; typing_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(79,65-79,70); use=FStar.FiniteSet.Base.fst(79,35-79,44)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x0)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x0))
    :qid typing_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
  :named typing_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
; interpretation_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(79,65-79,70); use=FStar.FiniteSet.Base.fst(79,35-79,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x1) @x0) (BoxBool false))
    :pattern ((ApplyTT (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x1) @x0))
    :qid interpretation_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
  :named interpretation_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
; Encoding query formula : forall (a: Prims.eqtype).
;   (* - Could not prove post-condition *)
;   FStar.FiniteSet.Base.has_elements (FStar.FunctionalExtensionality.on_domain a (fun _ -> false)) []
; Context: While encoding a query
; While typechecking the top-level declaration ‘let emptyset’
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
      (HasType @x0 Prims.eqtype)
      ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(79,35-79,44)
      (or
       label_1
       ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(79,35-79,44)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(79,35-79,44)
        (FStar.FiniteSet.Base.has_elements
         @x0
         (FStar.FunctionalExtensionality.on_domain
          U_zero
          U_zero
          @x0
          (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
          (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x0))
         (Prims.Nil U_zero @x0)))))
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

; QUERY ID: (FStar.FiniteSet.Base.emptyset, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.list_nonrepeating (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.FiniteSet.Base.mem (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.remove_repeats (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.remove_repeats.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.FiniteSet.Base.set_as_list (Term Term) Term)
(declare-fun FStar.IndefiniteDescription.indefinite_description_ghost (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Tm_abs_180cc1886254ce28eafaf86af905fd12 (Term Term Term) Term)
(declare-fun Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed (Term Term) Term)
; xs: list a -> prop
(declare-fun Tm_arrow_fee5f54c940342a0686fd52c28a13b14 (Term) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 (Term Term) Term)
(declare-fun Tm_refine_6f7ed314c16302398e68803a14017f08 (Universe Term) Term)
(declare-fun Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a (Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.FiniteSet.Base.list_nonrepeating @x0 @x1)
     (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating @x0 @x1))
    :qid @fuel_correspondence_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
  :named @fuel_correspondence_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_repeats; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(57,8-57,22); use=FStar.FiniteSet.Base.fst(57,8-57,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.FiniteSet.Base.remove_repeats @x0 @x1)
     (FStar.FiniteSet.Base.remove_repeats.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.FiniteSet.Base.remove_repeats @x0 @x1))
    :qid @fuel_correspondence_FStar.FiniteSet.Base.remove_repeats.fuel_instrumented))
  :named @fuel_correspondence_FStar.FiniteSet.Base.remove_repeats.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
  :named @fuel_irrelevance_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_repeats; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(57,8-57,22); use=FStar.FiniteSet.Base.fst(57,8-57,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.remove_repeats.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.FiniteSet.Base.remove_repeats.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.FiniteSet.Base.remove_repeats.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.FiniteSet.Base.remove_repeats.fuel_instrumented))
  :named @fuel_irrelevance_FStar.FiniteSet.Base.remove_repeats.fuel_instrumented))
; interpretation_Tm_arrow_fee5f54c940342a0686fd52c28a13b14
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,75-64,83); use=FStar.FiniteSet.Base.fst(64,46-64,74)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x1))
     (and
      ;; def=FStar.FiniteSet.Base.fst(64,75-64,83); use=FStar.FiniteSet.Base.fst(64,46-64,74)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Prims.list U_zero @x1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_fee5f54c940342a0686fd52c28a13b14.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x1)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_fee5f54c940342a0686fd52c28a13b14))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_fee5f54c940342a0686fd52c28a13b14))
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
; Equation for FStar.FiniteSet.Base.mem
;;; Fact-ids: Name FStar.FiniteSet.Base.mem; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(50,4-50,7); use=FStar.FiniteSet.Base.fst(50,4-50,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.FiniteSet.Base.mem @x0 @x1 @x2) (ApplyTT @x2 @x1))
    :pattern ((FStar.FiniteSet.Base.mem @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.mem))
  :named equation_FStar.FiniteSet.Base.mem))
; Equation for FStar.FiniteSet.Base.set_as_list
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(63,4-63,15); use=FStar.FiniteSet.Base.fst(63,4-63,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.FiniteSet.Base.set_as_list @x0 @x1)
     (FStar.FiniteSet.Base.remove_repeats
      @x0
      (FStar.IndefiniteDescription.indefinite_description_ghost
       U_zero
       (Prims.list U_zero @x0)
       (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1))))
    :pattern ((FStar.FiniteSet.Base.set_as_list @x0 @x1))
    :qid equation_FStar.FiniteSet.Base.set_as_list))
  :named equation_FStar.FiniteSet.Base.set_as_list))
; Equation for fuel-instrumented recursive function: FStar.FiniteSet.Base.list_nonrepeating
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Prims.list U_zero @x1)))
     (=
      (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 @x2))
       (ite
        (is-Prims.Nil @lb3)
        (BoxBool true)
        (ite
         (is-Prims.Cons @lb3)
         (Prims.op_AmpAmp
          (Prims.op_Negation
           (FStar.List.Tot.Base.mem @x1 (Prims.Cons_@hd @lb3) (Prims.Cons_@tl @lb3)))
          (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented @u0 @x1 (Prims.Cons_@tl @lb3)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
  :named equation_with_fuel_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.FiniteSet.Base.remove_repeats
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_repeats; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(57,8-57,22); use=FStar.FiniteSet.Base.fst(57,8-57,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Prims.list U_zero @x1)))
     (=
      (FStar.FiniteSet.Base.remove_repeats.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 @x2))
       (ite
        (is-Prims.Nil @lb3)
        (Prims.Nil U_zero @x1)
        (ite
         (is-Prims.Cons @lb3)
         (let ((@lb4 (FStar.List.Tot.Base.mem @x1 (Prims.Cons_@hd @lb3) (Prims.Cons_@tl @lb3))))
          (ite
           (= @lb4 (BoxBool true))
           (FStar.FiniteSet.Base.remove_repeats.fuel_instrumented @u0 @x1 (Prims.Cons_@tl @lb3))
           (Prims.Cons
            U_zero
            @x1
            (Prims.Cons_@hd @lb3)
            (FStar.FiniteSet.Base.remove_repeats.fuel_instrumented @u0 @x1 (Prims.Cons_@tl @lb3)))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.FiniteSet.Base.remove_repeats.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.FiniteSet.Base.remove_repeats.fuel_instrumented))
  :named equation_with_fuel_FStar.FiniteSet.Base.remove_repeats.fuel_instrumented))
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
; haseq for Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(63,9-63,81); use=FStar.FiniteSet.Base.fst(63,4-63,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x0 @x1))))
    :qid haseqTm_refine_2dd454cc6125a2d194c6f1e86fd520d3))
  :named haseqTm_refine_2dd454cc6125a2d194c6f1e86fd520d3))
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
; haseq for Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_repeats; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(58,2-58,82)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x0 @x1))))
    :qid haseqTm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
  :named haseqTm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
; interpretation_Tm_abs_180cc1886254ce28eafaf86af905fd12
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,95-64,127)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_180cc1886254ce28eafaf86af905fd12 @x1 @x2 @x3) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.bool
       (FStar.List.Tot.Base.mem @x1 @x0 @x2)
       (FStar.FiniteSet.Base.mem @x1 @x0 @x3))))
    :pattern ((ApplyTT (Tm_abs_180cc1886254ce28eafaf86af905fd12 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_180cc1886254ce28eafaf86af905fd12))
  :named interpretation_Tm_abs_180cc1886254ce28eafaf86af905fd12))
; interpretation_Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,95-64,127)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_180cc1886254ce28eafaf86af905fd12 @x1 @x0 @x2)))
    :pattern ((ApplyTT (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x1 @x2) @x0))
    :qid interpretation_Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed))
  :named interpretation_Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed))
; kinding_Tm_arrow_fee5f54c940342a0686fd52c28a13b14
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,75-64,83); use=FStar.FiniteSet.Base.fst(64,46-64,74)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_fee5f54c940342a0686fd52c28a13b14))
  :named kinding_Tm_arrow_fee5f54c940342a0686fd52c28a13b14))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,95-64,127)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_180cc1886254ce28eafaf86af905fd12 @x0 @x1 @x2)))
     ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,95-64,127)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x0)
        ;; def=FStar.FiniteSet.Base.fst(64,105-64,127); use=FStar.FiniteSet.Base.fst(64,105-64,127)
        (= (FStar.List.Tot.Base.mem @x0 @x3 @x1) (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))
       :qid l_quant_interp_0876f509688a4198d293aad46f2704f3.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_180cc1886254ce28eafaf86af905fd12 @x0 @x1 @x2))))
    :qid l_quant_interp_0876f509688a4198d293aad46f2704f3))
  :named l_quant_interp_0876f509688a4198d293aad46f2704f3))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(63,9-63,81); use=FStar.FiniteSet.Base.fst(63,4-63,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fsti(63,21-63,41); use=FStar.FiniteSet.Base.fst(63,4-63,15)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.list_nonrepeating @x2 @x1))
      ;; def=FStar.FiniteSet.Base.fsti(63,45-63,79); use=FStar.FiniteSet.Base.fst(63,4-63,15)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x2)
         ;; def=FStar.FiniteSet.Base.fsti(63,56-63,78); use=FStar.FiniteSet.Base.fst(63,4-63,15)
         (= (FStar.List.Tot.Base.mem @x2 @x4 @x1) (FStar.FiniteSet.Base.mem @x2 @x4 @x3)))
        :qid refinement_interpretation_Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3))
  :named refinement_interpretation_Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_repeats; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(58,2-58,82)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(58,14-58,34); use=FStar.FiniteSet.Base.fst(58,14-58,34)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.list_nonrepeating @x2 @x1))
      ;; def=FStar.FiniteSet.Base.fst(58,38-58,80); use=FStar.FiniteSet.Base.fst(58,38-58,80)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x2)
         ;; def=FStar.FiniteSet.Base.fst(58,49-58,79); use=FStar.FiniteSet.Base.fst(58,49-58,79)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(58,49-58,61); use=FStar.FiniteSet.Base.fst(58,49-58,61)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x4 @x1))
          ;; def=FStar.FiniteSet.Base.fst(58,67-58,79); use=FStar.FiniteSet.Base.fst(58,67-58,79)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x4 @x3))))
        :qid refinement_interpretation_Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
  :named refinement_interpretation_Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(63,9-63,81); use=FStar.FiniteSet.Base.fst(63,4-63,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3))
  :named refinement_kinding_Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_repeats; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(58,2-58,82)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
  :named refinement_kinding_Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Prims.list U_zero @x1)))
     (HasType (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
  :named token_correspondence_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_repeats; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(57,8-57,22); use=FStar.FiniteSet.Base.fst(57,8-57,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Prims.list U_zero @x1)))
     (HasType
      (FStar.FiniteSet.Base.remove_repeats.fuel_instrumented @u0 @x1 @x2)
      (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x1 @x2)))
    :pattern ((FStar.FiniteSet.Base.remove_repeats.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.FiniteSet.Base.remove_repeats.fuel_instrumented))
  :named token_correspondence_FStar.FiniteSet.Base.remove_repeats.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Prims.list U_zero @x0)))
     (HasType (FStar.FiniteSet.Base.list_nonrepeating @x0 @x1) Prims.bool))
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating @x0 @x1))
    :qid typing_FStar.FiniteSet.Base.list_nonrepeating))
  :named typing_FStar.FiniteSet.Base.list_nonrepeating))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.mem; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(50,4-50,7); use=FStar.FiniteSet.Base.fst(50,4-50,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.mem @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.FiniteSet.Base.mem @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.mem))
  :named typing_FStar.FiniteSet.Base.mem))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_repeats; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(57,8-57,22); use=FStar.FiniteSet.Base.fst(57,8-57,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Prims.list U_zero @x0)))
     (HasType
      (FStar.FiniteSet.Base.remove_repeats @x0 @x1)
      (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x0 @x1)))
    :pattern ((FStar.FiniteSet.Base.remove_repeats @x0 @x1))
    :qid typing_FStar.FiniteSet.Base.remove_repeats))
  :named typing_FStar.FiniteSet.Base.remove_repeats))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(63,4-63,15); use=FStar.FiniteSet.Base.fst(63,4-63,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.FiniteSet.Base.set @x0)))
     (HasType
      (FStar.FiniteSet.Base.set_as_list @x0 @x1)
      (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x0 @x1)))
    :pattern ((FStar.FiniteSet.Base.set_as_list @x0 @x1))
    :qid typing_FStar.FiniteSet.Base.set_as_list))
  :named typing_FStar.FiniteSet.Base.set_as_list))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
; typing_Tm_abs_180cc1886254ce28eafaf86af905fd12
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,95-64,127)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_180cc1886254ce28eafaf86af905fd12 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_180cc1886254ce28eafaf86af905fd12 @x0 @x1 @x2))
    :qid typing_Tm_abs_180cc1886254ce28eafaf86af905fd12))
  :named typing_Tm_abs_180cc1886254ce28eafaf86af905fd12))
; typing_Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,95-64,127)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1)
     (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x0))
    :pattern ((Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1))
    :qid typing_Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed))
  :named typing_Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed))
(push) ;; push{1
(declare-fun label_1 () Bool)



(declare-fun Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c (Term Term Term) Term)
; typing_Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(86,33-86,47); use=FStar.FiniteSet.Base.fst(86,2-86,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c @x0 @x1 @x2)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c @x0 @x1 @x2))
    :qid typing_Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c))
  :named typing_Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c))
; interpretation_Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(86,33-86,47); use=FStar.FiniteSet.Base.fst(86,2-86,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c @x1 @x2 @x3) @x0)
     (Prims.op_BarBar (Prims.op_Equality @x1 @x2 @x0) (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c))
  :named interpretation_Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c))
; Encoding query formula : forall (a: Prims.eqtype) (x: a) (s: FStar.FiniteSet.Base.set a).
;   (* - Could not prove post-condition *)
;   FStar.FiniteSet.Base.has_elements (FStar.FunctionalExtensionality.on_domain a
;         (fun x' -> x = x' || s x'))
;     (x :: FStar.FiniteSet.Base.set_as_list s)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let insert’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(86,2-86,11)
      (or
       label_1
       ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(86,2-86,11)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(86,2-86,11)
        (FStar.FiniteSet.Base.has_elements
         @x0
         (FStar.FunctionalExtensionality.on_domain
          U_zero
          U_zero
          @x0
          (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
          (Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c @x0 @x1 @x2))
         (Prims.Cons U_zero @x0 @x1 (FStar.FiniteSet.Base.set_as_list @x0 @x2))))))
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

; QUERY ID: (FStar.FiniteSet.Base.insert, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4)
     (Prims.l_and (Prims.eq2 (U_succ @u0) (Tm_type @u0) @x1 @x2) (Prims.eq2 @u0 @x1 @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_Prims.op_Equals_Equals_Equals))
  :named defn_equation_Prims.op_Equals_Equals_Equals))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Cons @u0 @x1 @x2) (BoxBool (is-Prims.Cons @x2)))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid disc_equation_Prims.Cons))
  :named disc_equation_Prims.Cons))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Nil @u0 @x1 @x2) (BoxBool (is-Prims.Nil @x2)))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid disc_equation_Prims.Nil))
  :named disc_equation_Prims.Nil))
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
     ;; def=Prims.fst(466,49-466,65); use=Prims.fst(466,49-466,65)
     (and
      ;; def=Prims.fst(466,49-466,55); use=Prims.fst(466,49-466,55)
      (= @x1 @x2)
      ;; def=Prims.fst(466,59-466,65); use=Prims.fst(466,59-466,65)
      (= @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid equation_Prims.op_Equals_Equals_Equals))
  :named equation_Prims.op_Equals_Equals_Equals))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 @x1)
      (HasType @x4 @x2))
     (HasType (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid typing_Prims.op_Equals_Equals_Equals))
  :named typing_Prims.op_Equals_Equals_Equals))
; free var typing
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (Prims.uu___is_Cons @u0 @x1 @x2) Prims.bool))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid typing_Prims.uu___is_Cons))
  :named typing_Prims.uu___is_Cons))
; free var typing
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (Prims.uu___is_Nil @u0 @x1 @x2) Prims.bool))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid typing_Prims.uu___is_Nil))
  :named typing_Prims.uu___is_Nil))
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; xs : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_1 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_1
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_1))
; ys : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_2 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_2
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_2))
(declare-fun Tm_refine_38ab3c47478d8be53664cc6719983213 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,22-102,39); use=FStar.FiniteSet.Base.fst(99,22-102,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_38ab3c47478d8be53664cc6719983213))
  :named refinement_kinding_Tm_refine_38ab3c47478d8be53664cc6719983213))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,22-102,39); use=FStar.FiniteSet.Base.fst(99,22-102,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(99,22-102,39); use=FStar.FiniteSet.Base.fst(99,22-102,39)
      ;; def=FStar.FiniteSet.Base.fst(99,22-102,39); use=FStar.FiniteSet.Base.fst(99,22-102,39)
      (or
       ;; def=FStar.FiniteSet.Base.fst(100,2-102,39); use=FStar.FiniteSet.Base.fst(100,2-102,39)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(100,2-102,39); use=FStar.FiniteSet.Base.fst(100,2-102,39)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.FiniteSet.Base.fst(99,22-102,39); use=FStar.FiniteSet.Base.fst(99,22-102,39)
       (and
        ;; def=FStar.FiniteSet.Base.fst(99,22-99,23); use=FStar.FiniteSet.Base.fst(99,22-99,23)
        (Valid
         ;; def=FStar.FiniteSet.Base.fst(99,22-99,23); use=FStar.FiniteSet.Base.fst(99,22-99,23)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.FiniteSet.Base.fst(99,34-102,39); use=FStar.FiniteSet.Base.fst(99,34-102,39)
        (or
         ;; def=FStar.FiniteSet.Base.fst(100,2-102,39); use=FStar.FiniteSet.Base.fst(100,2-102,39)
         (Valid
          ;; def=FStar.FiniteSet.Base.fst(100,2-102,39); use=FStar.FiniteSet.Base.fst(100,2-102,39)
          (Prims.precedes
           U_zero
           U_zero
           (Prims.list U_zero @x2)
           (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x3
           x_b7e5de572d8603e64ece0cd9fa03750b_1))
         ;; def=FStar.FiniteSet.Base.fst(99,34-102,39); use=FStar.FiniteSet.Base.fst(99,34-102,39)
         (and
          ;; def=FStar.FiniteSet.Base.fst(99,34-99,36); use=FStar.FiniteSet.Base.fst(99,34-99,36)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(99,34-99,36); use=FStar.FiniteSet.Base.fst(99,34-99,36)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x3
            x_b7e5de572d8603e64ece0cd9fa03750b_1))
          ;; def=FStar.FiniteSet.Base.fst(100,2-102,39); use=FStar.FiniteSet.Base.fst(100,2-102,39)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(100,2-102,39); use=FStar.FiniteSet.Base.fst(100,2-102,39)
           (Prims.precedes
            U_zero
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x1
            x_b7e5de572d8603e64ece0cd9fa03750b_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_38ab3c47478d8be53664cc6719983213))
  :named refinement_interpretation_Tm_refine_38ab3c47478d8be53664cc6719983213))
; haseq for Tm_refine_38ab3c47478d8be53664cc6719983213
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,22-102,39); use=FStar.FiniteSet.Base.fst(99,22-102,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1))))
    :qid haseqTm_refine_38ab3c47478d8be53664cc6719983213))
  :named haseqTm_refine_38ab3c47478d8be53664cc6719983213))
(declare-fun FStar.FiniteSet.Base.union_lists (Term Term Term) Term)

(declare-fun Tm_refine_4f66bcd1a830e3bf9add569516731d3d (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,61-99,131); use=FStar.FiniteSet.Base.fst(99,61-99,131)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4f66bcd1a830e3bf9add569516731d3d))
  :named refinement_kinding_Tm_refine_4f66bcd1a830e3bf9add569516731d3d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,61-99,131); use=FStar.FiniteSet.Base.fst(99,61-99,131)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(99,73-99,129); use=FStar.FiniteSet.Base.fst(99,73-99,129)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=FStar.FiniteSet.Base.fst(99,83-99,129); use=FStar.FiniteSet.Base.fst(99,83-99,129)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(99,83-99,95); use=FStar.FiniteSet.Base.fst(99,83-99,95)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x1))
          ;; def=FStar.FiniteSet.Base.fst(99,101-99,129); use=FStar.FiniteSet.Base.fst(99,101-99,129)
          (or
           ;; def=FStar.FiniteSet.Base.fst(99,101-99,113); use=FStar.FiniteSet.Base.fst(99,101-99,113)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x3))
           ;; def=FStar.FiniteSet.Base.fst(99,117-99,129); use=FStar.FiniteSet.Base.fst(99,117-99,129)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x4)))))
        :qid refinement_interpretation_Tm_refine_4f66bcd1a830e3bf9add569516731d3d.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4f66bcd1a830e3bf9add569516731d3d))
  :named refinement_interpretation_Tm_refine_4f66bcd1a830e3bf9add569516731d3d))
; haseq for Tm_refine_4f66bcd1a830e3bf9add569516731d3d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,61-99,131); use=FStar.FiniteSet.Base.fst(99,61-99,131)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2))))
    :qid haseqTm_refine_4f66bcd1a830e3bf9add569516731d3d))
  :named haseqTm_refine_4f66bcd1a830e3bf9add569516731d3d))
; xs: list a -> ys: list a {a << a \/ a === a /\ (xs << xs \/ xs === xs /\ ys << ys)}   -> zs: list a {forall (z: a). FLT.mem z zs <==> FLT.mem z xs \/ FLT.mem z ys}
(declare-fun Tm_arrow_af48bc7df9a733726c30438adc64fbd2 () Term)
; kinding_Tm_arrow_af48bc7df9a733726c30438adc64fbd2
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_af48bc7df9a733726c30438adc64fbd2 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_af48bc7df9a733726c30438adc64fbd2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,22-102,39); use=FStar.FiniteSet.Base.fst(99,22-102,39)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_af48bc7df9a733726c30438adc64fbd2)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_af48bc7df9a733726c30438adc64fbd2))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_af48bc7df9a733726c30438adc64fbd2))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_af48bc7df9a733726c30438adc64fbd2))
; interpretation_Tm_arrow_af48bc7df9a733726c30438adc64fbd2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,22-102,39); use=FStar.FiniteSet.Base.fst(99,22-102,39)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_af48bc7df9a733726c30438adc64fbd2)
     (and
      ;; def=FStar.FiniteSet.Base.fst(99,22-102,39); use=FStar.FiniteSet.Base.fst(99,22-102,39)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Prims.list U_zero @x1))
          (HasType @x3 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_af48bc7df9a733726c30438adc64fbd2.1))
      (IsTotFun @x0)
      ;; def=FStar.FiniteSet.Base.fst(99,22-102,39); use=FStar.FiniteSet.Base.fst(99,22-102,39)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_af48bc7df9a733726c30438adc64fbd2.2))
      ;; def=FStar.FiniteSet.Base.fst(99,22-102,39); use=FStar.FiniteSet.Base.fst(99,22-102,39)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (Prims.list U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_af48bc7df9a733726c30438adc64fbd2.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_af48bc7df9a733726c30438adc64fbd2))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_af48bc7df9a733726c30438adc64fbd2))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_af48bc7df9a733726c30438adc64fbd2))
(declare-fun FStar.FiniteSet.Base.union_lists@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,8-99,19); use=FStar.FiniteSet.Base.fst(99,8-99,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.FiniteSet.Base.union_lists@tok @x0) @x1) @x2)
     (FStar.FiniteSet.Base.union_lists @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.FiniteSet.Base.union_lists@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.FiniteSet.Base.union_lists))
  :named token_correspondence_FStar.FiniteSet.Base.union_lists))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,8-99,19); use=FStar.FiniteSet.Base.fst(99,8-99,19)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType FStar.FiniteSet.Base.union_lists@tok Tm_arrow_af48bc7df9a733726c30438adc64fbd2))
     ;; def=FStar.FiniteSet.Base.fst(99,8-99,19); use=FStar.FiniteSet.Base.fst(99,8-99,19)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.FiniteSet.Base.union_lists@tok @x1) @x2) @x3)
        (FStar.FiniteSet.Base.union_lists @x1 @x2 @x3))
       :pattern ((FStar.FiniteSet.Base.union_lists @x1 @x2 @x3))
       :qid function_token_typing_FStar.FiniteSet.Base.union_lists.1)))
    :pattern ((ApplyTT @x0 FStar.FiniteSet.Base.union_lists@tok))
    :qid function_token_typing_FStar.FiniteSet.Base.union_lists))
  :named function_token_typing_FStar.FiniteSet.Base.union_lists))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,8-99,19); use=FStar.FiniteSet.Base.fst(99,8-99,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Prims.list U_zero @x0))
      (HasType @x2 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1)))
     (HasType
      (FStar.FiniteSet.Base.union_lists @x0 @x1 @x2)
      (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2)))
    :pattern ((FStar.FiniteSet.Base.union_lists @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.union_lists))
  :named typing_FStar.FiniteSet.Base.union_lists))
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_352df97b550f231812e647b6f2c27163 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_352df97b550f231812e647b6f2c27163 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_352df97b550f231812e647b6f2c27163))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,61-99,131); use=FStar.FiniteSet.Base.fst(100,2-102,39)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_352df97b550f231812e647b6f2c27163)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(99,73-99,129); use=FStar.FiniteSet.Base.fst(100,2-102,39)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.FiniteSet.Base.fst(99,83-99,129); use=FStar.FiniteSet.Base.fst(100,2-102,39)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(99,83-99,95); use=FStar.FiniteSet.Base.fst(100,2-102,39)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x1))
          ;; def=FStar.FiniteSet.Base.fst(99,101-99,129); use=FStar.FiniteSet.Base.fst(100,2-102,39)
          (or
           ;; def=FStar.FiniteSet.Base.fst(99,101-99,113); use=FStar.FiniteSet.Base.fst(100,2-102,39)
           (BoxBool_proj_0
            (FStar.List.Tot.Base.mem
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x2
             x_b7e5de572d8603e64ece0cd9fa03750b_1))
           ;; def=FStar.FiniteSet.Base.fst(99,117-99,129); use=FStar.FiniteSet.Base.fst(100,2-102,39)
           (BoxBool_proj_0
            (FStar.List.Tot.Base.mem
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x2
             x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
        :qid refinement_interpretation_Tm_refine_352df97b550f231812e647b6f2c27163.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_352df97b550f231812e647b6f2c27163))
    :qid refinement_interpretation_Tm_refine_352df97b550f231812e647b6f2c27163))
  :named refinement_interpretation_Tm_refine_352df97b550f231812e647b6f2c27163))
; haseq for Tm_refine_352df97b550f231812e647b6f2c27163
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_352df97b550f231812e647b6f2c27163))
   (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_352df97b550f231812e647b6f2c27163))
(declare-fun Tm_refine_657acc7694251a8d5c7d13a1e1c61f33 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,61-99,131); use=FStar.FiniteSet.Base.fst(100,2-102,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_657acc7694251a8d5c7d13a1e1c61f33 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_657acc7694251a8d5c7d13a1e1c61f33 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_657acc7694251a8d5c7d13a1e1c61f33))
  :named refinement_kinding_Tm_refine_657acc7694251a8d5c7d13a1e1c61f33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,61-99,131); use=FStar.FiniteSet.Base.fst(100,2-102,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_657acc7694251a8d5c7d13a1e1c61f33 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(99,73-99,129); use=FStar.FiniteSet.Base.fst(100,2-102,39)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.FiniteSet.Base.fst(99,83-99,129); use=FStar.FiniteSet.Base.fst(100,2-102,39)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(99,83-99,95); use=FStar.FiniteSet.Base.fst(100,2-102,39)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x1))
          ;; def=FStar.FiniteSet.Base.fst(99,101-99,129); use=FStar.FiniteSet.Base.fst(100,2-102,39)
          (or
           ;; def=FStar.FiniteSet.Base.fst(99,101-99,113); use=FStar.FiniteSet.Base.fst(100,2-102,39)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x2))
           ;; def=FStar.FiniteSet.Base.fst(99,117-99,129); use=FStar.FiniteSet.Base.fst(100,2-102,39)
           (BoxBool_proj_0
            (FStar.List.Tot.Base.mem
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x3
             x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
        :qid refinement_interpretation_Tm_refine_657acc7694251a8d5c7d13a1e1c61f33.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_657acc7694251a8d5c7d13a1e1c61f33 @x2)))
    :qid refinement_interpretation_Tm_refine_657acc7694251a8d5c7d13a1e1c61f33))
  :named refinement_interpretation_Tm_refine_657acc7694251a8d5c7d13a1e1c61f33))
; haseq for Tm_refine_657acc7694251a8d5c7d13a1e1c61f33
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,61-99,131); use=FStar.FiniteSet.Base.fst(100,2-102,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_657acc7694251a8d5c7d13a1e1c61f33 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_657acc7694251a8d5c7d13a1e1c61f33 @x0))))
    :qid haseqTm_refine_657acc7694251a8d5c7d13a1e1c61f33))
  :named haseqTm_refine_657acc7694251a8d5c7d13a1e1c61f33))


; Encoding query formula : forall (k:
;   Prims.pure_post (zs:
;       Prims.list a
;         { forall (z: a).
;             FStar.List.Tot.Base.mem z zs <==>
;             FStar.List.Tot.Base.mem z xs \/ FStar.List.Tot.Base.mem z ys })).
;   (forall (x:
;       zs:
;       Prims.list a
;         { forall (z: a).
;             FStar.List.Tot.Base.mem z zs <==>
;             FStar.List.Tot.Base.mem z xs \/ FStar.List.Tot.Base.mem z ys }).
;       {:pattern Prims.guard_free (k x)}
;       k x) ==>
;   (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;   (xs == [] ==>
;     (forall (z: a).
;         FStar.List.Tot.Base.mem z ys <==>
;         FStar.List.Tot.Base.mem z xs \/ FStar.List.Tot.Base.mem z ys)) /\
;   (~(Nil? xs) ==>
;     (forall (b: a) (b: Prims.list a).
;         xs == b :: b ==>
;         (a << a \/ (b << xs \/ b === xs /\ ys << ys)) /\
;         (forall (any_result: Prims.list a).
;             ys == any_result ==>
;             (forall (any_result:
;                 zs:
;                 Prims.list a
;                   { forall (z: a).
;                       FStar.List.Tot.Base.mem z zs <==>
;                       FStar.List.Tot.Base.mem z b \/ FStar.List.Tot.Base.mem z ys }).
;                 FStar.FiniteSet.Base.union_lists b ys == any_result ==>
;                 (forall (return_val:
;                     zs:
;                     Prims.list a
;                       { forall (z: a).
;                           FStar.List.Tot.Base.mem z zs <==>
;                           FStar.List.Tot.Base.mem z b \/ FStar.List.Tot.Base.mem z ys }).
;                     return_val == FStar.FiniteSet.Base.union_lists b ys ==>
;                     FStar.FiniteSet.Base.union_lists b ys == return_val ==>
;                     (forall (any_result: Prims.list a).
;                         b :: FStar.FiniteSet.Base.union_lists b ys == any_result ==>
;                         (forall (z: a).
;                             FStar.List.Tot.Base.mem z (b :: FStar.FiniteSet.Base.union_lists b ys) <==>
;                             FStar.List.Tot.Base.mem z xs \/ FStar.List.Tot.Base.mem z ys)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec union_lists’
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
       (HasType @x0 (Prims.pure_post U_zero Tm_refine_352df97b550f231812e647b6f2c27163))
       ;; def=Prims.fst(368,29-368,90); use=FStar.FiniteSet.Base.fst(100,2-102,39)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(100,2-102,39)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(100,2-102,39)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(100,2-102,39)
      (and
       (implies
        ;; def=FStar.FiniteSet.Base.fst(99,34-99,36); use=FStar.FiniteSet.Base.fst(100,8-100,10)
        (and
         ;; def=FStar.FiniteSet.Base.fst(99,34-99,36); use=FStar.FiniteSet.Base.fst(100,8-100,10)
         (not
          ;; def=FStar.FiniteSet.Base.fst(99,34-99,36); use=FStar.FiniteSet.Base.fst(100,8-100,10)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1)))
         ;; def=FStar.FiniteSet.Base.fst(99,34-99,36); use=FStar.FiniteSet.Base.fst(100,8-100,10)
         (not
          ;; def=FStar.FiniteSet.Base.fst(99,34-99,36); use=FStar.FiniteSet.Base.fst(100,8-100,10)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1))))
        label_1)
       (implies
        ;; def=FStar.FiniteSet.Base.fst(99,34-101,6); use=FStar.FiniteSet.Base.fst(100,8-101,6)
        (=
         x_b7e5de572d8603e64ece0cd9fa03750b_1
         (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.FiniteSet.Base.fst(99,73-99,129); use=FStar.FiniteSet.Base.fst(101,10-101,12)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=FStar.FiniteSet.Base.fst(99,83-99,129); use=FStar.FiniteSet.Base.fst(101,10-101,12)
           (or
            label_2
            ;; def=FStar.FiniteSet.Base.fst(99,83-99,129); use=FStar.FiniteSet.Base.fst(101,10-101,12)
            (iff
             ;; def=FStar.FiniteSet.Base.fst(99,83-99,95); use=FStar.FiniteSet.Base.fst(101,10-101,12)
             (BoxBool_proj_0
              (FStar.List.Tot.Base.mem
               x_9cd1733a5204f989dbb2f01d5984df93_0
               @x1
               x_b7e5de572d8603e64ece0cd9fa03750b_2))
             ;; def=FStar.FiniteSet.Base.fst(99,101-99,129); use=FStar.FiniteSet.Base.fst(101,10-101,12)
             (or
              ;; def=FStar.FiniteSet.Base.fst(99,101-99,113); use=FStar.FiniteSet.Base.fst(101,10-101,12)
              (BoxBool_proj_0
               (FStar.List.Tot.Base.mem
                x_9cd1733a5204f989dbb2f01d5984df93_0
                @x1
                x_b7e5de572d8603e64ece0cd9fa03750b_1))
              ;; def=FStar.FiniteSet.Base.fst(99,117-99,129); use=FStar.FiniteSet.Base.fst(101,10-101,12)
              (BoxBool_proj_0
               (FStar.List.Tot.Base.mem
                x_9cd1733a5204f989dbb2f01d5984df93_0
                @x1
                x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
          :qid @query.2)))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.FiniteSet.Base.fst(100,2-102,39)
        (not
         ;; def=FStar.FiniteSet.Base.fst(99,34-99,36); use=FStar.FiniteSet.Base.fst(100,8-100,10)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b7e5de572d8603e64ece0cd9fa03750b_1)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(100,2-102,39)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(100,2-102,39)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.FiniteSet.Base.fst(99,34-102,12); use=FStar.FiniteSet.Base.fst(100,8-102,12)
               (=
                x_b7e5de572d8603e64ece0cd9fa03750b_1
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(100,2-102,39)
              (and
               ;; def=FStar.FiniteSet.Base.fst(99,22-102,39); use=FStar.FiniteSet.Base.fst(102,37-102,39)
               (or
                label_3
                ;; def=FStar.FiniteSet.Base.fst(100,2-102,39); use=FStar.FiniteSet.Base.fst(102,37-102,39)
                (Valid
                 ;; def=FStar.FiniteSet.Base.fst(100,2-102,39); use=FStar.FiniteSet.Base.fst(102,37-102,39)
                 (Prims.precedes
                  (U_succ U_zero)
                  (U_succ U_zero)
                  Prims.eqtype
                  Prims.eqtype
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_9cd1733a5204f989dbb2f01d5984df93_0))
                ;; def=FStar.FiniteSet.Base.fst(100,2-102,39); use=FStar.FiniteSet.Base.fst(102,37-102,39)
                (Valid
                 ;; def=FStar.FiniteSet.Base.fst(100,2-102,39); use=FStar.FiniteSet.Base.fst(102,37-102,39)
                 (Prims.precedes
                  U_zero
                  U_zero
                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                  @x2
                  x_b7e5de572d8603e64ece0cd9fa03750b_1))
                ;; def=FStar.FiniteSet.Base.fst(99,34-102,39); use=FStar.FiniteSet.Base.fst(102,37-102,39)
                (and
                 ;; def=FStar.FiniteSet.Base.fst(99,34-99,36); use=FStar.FiniteSet.Base.fst(102,37-102,39)
                 (Valid
                  ;; def=FStar.FiniteSet.Base.fst(99,34-99,36); use=FStar.FiniteSet.Base.fst(102,37-102,39)
                  (Prims.op_Equals_Equals_Equals
                   U_zero
                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                   @x2
                   x_b7e5de572d8603e64ece0cd9fa03750b_1))
                 ;; def=FStar.FiniteSet.Base.fst(100,2-102,39); use=FStar.FiniteSet.Base.fst(102,37-102,39)
                 (Valid
                  ;; def=FStar.FiniteSet.Base.fst(100,2-102,39); use=FStar.FiniteSet.Base.fst(102,37-102,39)
                  (Prims.precedes
                   U_zero
                   U_zero
                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                   x_b7e5de572d8603e64ece0cd9fa03750b_2
                   x_b7e5de572d8603e64ece0cd9fa03750b_2))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(100,2-102,39)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                   ;; def=FStar.FiniteSet.Base.fst(99,47-99,49); use=FStar.FiniteSet.Base.fst(100,2-102,39)
                   (= x_b7e5de572d8603e64ece0cd9fa03750b_2 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(100,2-102,39)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Tm_refine_657acc7694251a8d5c7d13a1e1c61f33 @x2))
                      ;; def=FStar.FiniteSet.Base.fst(99,61-102,39); use=FStar.FiniteSet.Base.fst(102,22-102,39)
                      (=
                       (FStar.FiniteSet.Base.union_lists
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        @x2
                        x_b7e5de572d8603e64ece0cd9fa03750b_2)
                       @x4))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.FiniteSet.Base.fst(100,2-102,39)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Tm_refine_657acc7694251a8d5c7d13a1e1c61f33 @x2))
                         ;; def=Prims.fst(322,26-322,41); use=FStar.FiniteSet.Base.fst(100,2-102,39)
                         (=
                          @x5
                          (FStar.FiniteSet.Base.union_lists
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           @x2
                           x_b7e5de572d8603e64ece0cd9fa03750b_2))
                         ;; def=Prims.fst(578,20-578,22); use=FStar.FiniteSet.Base.fst(100,2-102,39)
                         (=
                          (FStar.FiniteSet.Base.union_lists
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           @x2
                           x_b7e5de572d8603e64ece0cd9fa03750b_2)
                          @x5))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(100,2-102,39)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                            ;; def=FStar.FiniteSet.Base.fst(99,61-102,39); use=FStar.FiniteSet.Base.fst(100,2-102,39)
                            (=
                             (Prims.Cons
                              U_zero
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              @x1
                              (FStar.FiniteSet.Base.union_lists
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               @x2
                               x_b7e5de572d8603e64ece0cd9fa03750b_2))
                             @x6))
                           ;; def=FStar.FiniteSet.Base.fst(99,73-99,129); use=FStar.FiniteSet.Base.fst(102,16-102,39)
                           (forall ((@x7 Term))
                            (! (implies
                              (HasType @x7 x_9cd1733a5204f989dbb2f01d5984df93_0)
                              ;; def=FStar.FiniteSet.Base.fst(99,83-99,129); use=FStar.FiniteSet.Base.fst(102,16-102,39)
                              (or
                               label_4
                               ;; def=FStar.FiniteSet.Base.fst(99,83-99,129); use=FStar.FiniteSet.Base.fst(102,16-102,39)
                               (iff
                                ;; def=FStar.FiniteSet.Base.fst(99,83-99,95); use=FStar.FiniteSet.Base.fst(102,16-102,39)
                                (BoxBool_proj_0
                                 (FStar.List.Tot.Base.mem
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x7
                                  (Prims.Cons
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   @x1
                                   (FStar.FiniteSet.Base.union_lists
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x2
                                    x_b7e5de572d8603e64ece0cd9fa03750b_2))))
                                ;; def=FStar.FiniteSet.Base.fst(99,101-99,129); use=FStar.FiniteSet.Base.fst(102,16-102,39)
                                (or
                                 ;; def=FStar.FiniteSet.Base.fst(99,101-99,113); use=FStar.FiniteSet.Base.fst(102,16-102,39)
                                 (BoxBool_proj_0
                                  (FStar.List.Tot.Base.mem
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   @x7
                                   x_b7e5de572d8603e64ece0cd9fa03750b_1))
                                 ;; def=FStar.FiniteSet.Base.fst(99,117-99,129); use=FStar.FiniteSet.Base.fst(102,16-102,39)
                                 (BoxBool_proj_0
                                  (FStar.List.Tot.Base.mem
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   @x7
                                   x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
                             :qid @query.9)))
                          :qid @query.8)))
                       :qid @query.7)))
                    :qid @query.6)))
                 :qid @query.5))))
             :qid @query.4)))
          :qid @query.3)))))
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

; QUERY ID: (FStar.FiniteSet.Base.union_lists, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.union_lists (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.union_lists.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun Tm_refine_4f66bcd1a830e3bf9add569516731d3d (Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.FiniteSet.Base.union_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,8-99,19); use=FStar.FiniteSet.Base.fst(99,8-99,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.union_lists @x0 @x1 @x2)
     (FStar.FiniteSet.Base.union_lists.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.FiniteSet.Base.union_lists @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.FiniteSet.Base.union_lists.fuel_instrumented))
  :named @fuel_correspondence_FStar.FiniteSet.Base.union_lists.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.FiniteSet.Base.union_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,8-99,19); use=FStar.FiniteSet.Base.fst(99,8-99,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FiniteSet.Base.union_lists.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.FiniteSet.Base.union_lists.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.FiniteSet.Base.union_lists.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.FiniteSet.Base.union_lists.fuel_instrumented))
  :named @fuel_irrelevance_FStar.FiniteSet.Base.union_lists.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.FiniteSet.Base.union_lists
;;; Fact-ids: Name FStar.FiniteSet.Base.union_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,8-99,19); use=FStar.FiniteSet.Base.fst(99,8-99,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Prims.list U_zero @x1))
      (HasType @x3 (Prims.list U_zero @x1)))
     (=
      (FStar.FiniteSet.Base.union_lists.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x2))
       (ite
        (is-Prims.Nil @lb4)
        @x3
        (ite
         (is-Prims.Cons @lb4)
         (Prims.Cons
          U_zero
          @x1
          (Prims.Cons_@hd @lb4)
          (FStar.FiniteSet.Base.union_lists.fuel_instrumented @u0 @x1 (Prims.Cons_@tl @lb4) @x3))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.FiniteSet.Base.union_lists.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.FiniteSet.Base.union_lists.fuel_instrumented))
  :named equation_with_fuel_FStar.FiniteSet.Base.union_lists.fuel_instrumented))
; haseq for Tm_refine_4f66bcd1a830e3bf9add569516731d3d
;;; Fact-ids: Name FStar.FiniteSet.Base.union_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,61-99,131); use=FStar.FiniteSet.Base.fst(99,61-99,131)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2))))
    :qid haseqTm_refine_4f66bcd1a830e3bf9add569516731d3d))
  :named haseqTm_refine_4f66bcd1a830e3bf9add569516731d3d))
; refinement_interpretation
;;; Fact-ids: Name FStar.FiniteSet.Base.union_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,61-99,131); use=FStar.FiniteSet.Base.fst(99,61-99,131)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(99,73-99,129); use=FStar.FiniteSet.Base.fst(99,73-99,129)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=FStar.FiniteSet.Base.fst(99,83-99,129); use=FStar.FiniteSet.Base.fst(99,83-99,129)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(99,83-99,95); use=FStar.FiniteSet.Base.fst(99,83-99,95)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x1))
          ;; def=FStar.FiniteSet.Base.fst(99,101-99,129); use=FStar.FiniteSet.Base.fst(99,101-99,129)
          (or
           ;; def=FStar.FiniteSet.Base.fst(99,101-99,113); use=FStar.FiniteSet.Base.fst(99,101-99,113)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x3))
           ;; def=FStar.FiniteSet.Base.fst(99,117-99,129); use=FStar.FiniteSet.Base.fst(99,117-99,129)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x4)))))
        :qid refinement_interpretation_Tm_refine_4f66bcd1a830e3bf9add569516731d3d.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4f66bcd1a830e3bf9add569516731d3d))
  :named refinement_interpretation_Tm_refine_4f66bcd1a830e3bf9add569516731d3d))
; refinement kinding
;;; Fact-ids: Name FStar.FiniteSet.Base.union_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,61-99,131); use=FStar.FiniteSet.Base.fst(99,61-99,131)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4f66bcd1a830e3bf9add569516731d3d))
  :named refinement_kinding_Tm_refine_4f66bcd1a830e3bf9add569516731d3d))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.FiniteSet.Base.union_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,8-99,19); use=FStar.FiniteSet.Base.fst(99,8-99,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Prims.list U_zero @x1))
      (HasType @x3 (Prims.list U_zero @x1)))
     (HasType
      (FStar.FiniteSet.Base.union_lists.fuel_instrumented @u0 @x1 @x2 @x3)
      (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x1 @x2 @x3)))
    :pattern ((FStar.FiniteSet.Base.union_lists.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.FiniteSet.Base.union_lists.fuel_instrumented))
  :named token_correspondence_FStar.FiniteSet.Base.union_lists.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,8-99,19); use=FStar.FiniteSet.Base.fst(99,8-99,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Prims.list U_zero @x0))
      (HasType @x2 (Prims.list U_zero @x0)))
     (HasType
      (FStar.FiniteSet.Base.union_lists @x0 @x1 @x2)
      (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2)))
    :pattern ((FStar.FiniteSet.Base.union_lists @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.union_lists))
  :named typing_FStar.FiniteSet.Base.union_lists))
(push) ;; push{1
(declare-fun label_1 () Bool)



(declare-fun Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad (Term Term Term) Term)
; typing_Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(105,32-105,44); use=FStar.FiniteSet.Base.fst(105,2-105,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad @x0 @x1 @x2)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad @x0 @x1 @x2))
    :qid typing_Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad))
  :named typing_Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad))
; interpretation_Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(105,32-105,44); use=FStar.FiniteSet.Base.fst(105,2-105,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad @x1 @x2 @x3) @x0)
     (Prims.op_BarBar (ApplyTT @x2 @x0) (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad))
  :named interpretation_Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad))
; Encoding query formula : forall (a: Prims.eqtype) (s1: FStar.FiniteSet.Base.set a) (s2: FStar.FiniteSet.Base.set a).
;   (* - Could not prove post-condition *)
;   FStar.FiniteSet.Base.has_elements (FStar.FunctionalExtensionality.on_domain a
;         (fun x -> s1 x || s2 x))
;     (FStar.FiniteSet.Base.union_lists (FStar.FiniteSet.Base.set_as_list s1)
;         (FStar.FiniteSet.Base.set_as_list s2))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union’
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
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(105,2-105,11)
      (or
       label_1
       ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(105,2-105,11)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(105,2-105,11)
        (FStar.FiniteSet.Base.has_elements
         @x0
         (FStar.FunctionalExtensionality.on_domain
          U_zero
          U_zero
          @x0
          (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
          (Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad @x0 @x1 @x2))
         (FStar.FiniteSet.Base.union_lists
          @x0
          (FStar.FiniteSet.Base.set_as_list @x0 @x1)
          (FStar.FiniteSet.Base.set_as_list @x0 @x2))))))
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

; QUERY ID: (FStar.FiniteSet.Base.union, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; xs : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_1 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_1
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_1))
; ys : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_2 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_2
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_2))
(declare-fun Tm_refine_38ab3c47478d8be53664cc6719983213 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(111,26-115,91); use=FStar.FiniteSet.Base.fst(111,26-115,91)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_38ab3c47478d8be53664cc6719983213))
  :named refinement_kinding_Tm_refine_38ab3c47478d8be53664cc6719983213))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(111,26-115,91); use=FStar.FiniteSet.Base.fst(111,26-115,91)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(111,26-115,91); use=FStar.FiniteSet.Base.fst(111,26-115,91)
      ;; def=FStar.FiniteSet.Base.fst(111,26-115,91); use=FStar.FiniteSet.Base.fst(111,26-115,91)
      (or
       ;; def=FStar.FiniteSet.Base.fst(113,2-115,91); use=FStar.FiniteSet.Base.fst(113,2-115,91)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(113,2-115,91); use=FStar.FiniteSet.Base.fst(113,2-115,91)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.FiniteSet.Base.fst(111,26-115,91); use=FStar.FiniteSet.Base.fst(111,26-115,91)
       (and
        ;; def=FStar.FiniteSet.Base.fst(111,26-111,27); use=FStar.FiniteSet.Base.fst(111,26-111,27)
        (Valid
         ;; def=FStar.FiniteSet.Base.fst(111,26-111,27); use=FStar.FiniteSet.Base.fst(111,26-111,27)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.FiniteSet.Base.fst(111,38-115,91); use=FStar.FiniteSet.Base.fst(111,38-115,91)
        (or
         ;; def=FStar.FiniteSet.Base.fst(113,2-115,91); use=FStar.FiniteSet.Base.fst(113,2-115,91)
         (Valid
          ;; def=FStar.FiniteSet.Base.fst(113,2-115,91); use=FStar.FiniteSet.Base.fst(113,2-115,91)
          (Prims.precedes
           U_zero
           U_zero
           (Prims.list U_zero @x2)
           (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x3
           x_b7e5de572d8603e64ece0cd9fa03750b_1))
         ;; def=FStar.FiniteSet.Base.fst(111,38-115,91); use=FStar.FiniteSet.Base.fst(111,38-115,91)
         (and
          ;; def=FStar.FiniteSet.Base.fst(111,38-111,40); use=FStar.FiniteSet.Base.fst(111,38-111,40)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(111,38-111,40); use=FStar.FiniteSet.Base.fst(111,38-111,40)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x3
            x_b7e5de572d8603e64ece0cd9fa03750b_1))
          ;; def=FStar.FiniteSet.Base.fst(113,2-115,91); use=FStar.FiniteSet.Base.fst(113,2-115,91)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(113,2-115,91); use=FStar.FiniteSet.Base.fst(113,2-115,91)
           (Prims.precedes
            U_zero
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x1
            x_b7e5de572d8603e64ece0cd9fa03750b_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_38ab3c47478d8be53664cc6719983213))
  :named refinement_interpretation_Tm_refine_38ab3c47478d8be53664cc6719983213))
; haseq for Tm_refine_38ab3c47478d8be53664cc6719983213
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(111,26-115,91); use=FStar.FiniteSet.Base.fst(111,26-115,91)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1))))
    :qid haseqTm_refine_38ab3c47478d8be53664cc6719983213))
  :named haseqTm_refine_38ab3c47478d8be53664cc6719983213))
(declare-fun FStar.FiniteSet.Base.intersect_lists (Term Term Term) Term)

(declare-fun Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(112,2-112,72); use=FStar.FiniteSet.Base.fst(112,2-112,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
  :named refinement_kinding_Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(112,2-112,72); use=FStar.FiniteSet.Base.fst(112,2-112,72)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(112,14-112,70); use=FStar.FiniteSet.Base.fst(112,14-112,70)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=FStar.FiniteSet.Base.fst(112,24-112,70); use=FStar.FiniteSet.Base.fst(112,24-112,70)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(112,24-112,36); use=FStar.FiniteSet.Base.fst(112,24-112,36)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x1))
          ;; def=FStar.FiniteSet.Base.fst(112,42-112,70); use=FStar.FiniteSet.Base.fst(112,42-112,70)
          (and
           ;; def=FStar.FiniteSet.Base.fst(112,42-112,54); use=FStar.FiniteSet.Base.fst(112,42-112,54)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x3))
           ;; def=FStar.FiniteSet.Base.fst(112,58-112,70); use=FStar.FiniteSet.Base.fst(112,58-112,70)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x4)))))
        :qid refinement_interpretation_Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
  :named refinement_interpretation_Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
; haseq for Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(112,2-112,72); use=FStar.FiniteSet.Base.fst(112,2-112,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x0 @x1 @x2))))
    :qid haseqTm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
  :named haseqTm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
; xs: list a -> ys: list a {a << a \/ a === a /\ (xs << xs \/ xs === xs /\ ys << ys)}   -> zs: list a {forall (z: a). FLT.mem z zs <==> FLT.mem z xs /\ FLT.mem z ys}
(declare-fun Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce () Term)
; kinding_Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(111,26-115,91); use=FStar.FiniteSet.Base.fst(111,26-115,91)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce))
; interpretation_Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(111,26-115,91); use=FStar.FiniteSet.Base.fst(111,26-115,91)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce)
     (and
      ;; def=FStar.FiniteSet.Base.fst(111,26-115,91); use=FStar.FiniteSet.Base.fst(111,26-115,91)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Prims.list U_zero @x1))
          (HasType @x3 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce.1))
      (IsTotFun @x0)
      ;; def=FStar.FiniteSet.Base.fst(111,26-115,91); use=FStar.FiniteSet.Base.fst(111,26-115,91)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce.2))
      ;; def=FStar.FiniteSet.Base.fst(111,26-115,91); use=FStar.FiniteSet.Base.fst(111,26-115,91)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (Prims.list U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce))
(declare-fun FStar.FiniteSet.Base.intersect_lists@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(111,8-111,23); use=FStar.FiniteSet.Base.fst(111,8-111,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.FiniteSet.Base.intersect_lists@tok @x0) @x1) @x2)
     (FStar.FiniteSet.Base.intersect_lists @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.FiniteSet.Base.intersect_lists@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.FiniteSet.Base.intersect_lists))
  :named token_correspondence_FStar.FiniteSet.Base.intersect_lists))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(111,8-111,23); use=FStar.FiniteSet.Base.fst(111,8-111,23)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType FStar.FiniteSet.Base.intersect_lists@tok Tm_arrow_38e04bb5c4d43d74144ac23d7c7391ce))
     ;; def=FStar.FiniteSet.Base.fst(111,8-111,23); use=FStar.FiniteSet.Base.fst(111,8-111,23)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.FiniteSet.Base.intersect_lists@tok @x1) @x2) @x3)
        (FStar.FiniteSet.Base.intersect_lists @x1 @x2 @x3))
       :pattern ((FStar.FiniteSet.Base.intersect_lists @x1 @x2 @x3))
       :qid function_token_typing_FStar.FiniteSet.Base.intersect_lists.1)))
    :pattern ((ApplyTT @x0 FStar.FiniteSet.Base.intersect_lists@tok))
    :qid function_token_typing_FStar.FiniteSet.Base.intersect_lists))
  :named function_token_typing_FStar.FiniteSet.Base.intersect_lists))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(111,8-111,23); use=FStar.FiniteSet.Base.fst(111,8-111,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Prims.list U_zero @x0))
      (HasType @x2 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1)))
     (HasType
      (FStar.FiniteSet.Base.intersect_lists @x0 @x1 @x2)
      (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x0 @x1 @x2)))
    :pattern ((FStar.FiniteSet.Base.intersect_lists @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.intersect_lists))
  :named typing_FStar.FiniteSet.Base.intersect_lists))
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7eb444f65b41cc343ebb54aacf233174 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_7eb444f65b41cc343ebb54aacf233174 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_7eb444f65b41cc343ebb54aacf233174))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(112,2-112,72); use=FStar.FiniteSet.Base.fst(113,2-115,91)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_7eb444f65b41cc343ebb54aacf233174)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(112,14-112,70); use=FStar.FiniteSet.Base.fst(113,2-115,91)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.FiniteSet.Base.fst(112,24-112,70); use=FStar.FiniteSet.Base.fst(113,2-115,91)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(112,24-112,36); use=FStar.FiniteSet.Base.fst(113,2-115,91)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x1))
          ;; def=FStar.FiniteSet.Base.fst(112,42-112,70); use=FStar.FiniteSet.Base.fst(113,2-115,91)
          (and
           ;; def=FStar.FiniteSet.Base.fst(112,42-112,54); use=FStar.FiniteSet.Base.fst(113,2-115,91)
           (BoxBool_proj_0
            (FStar.List.Tot.Base.mem
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x2
             x_b7e5de572d8603e64ece0cd9fa03750b_1))
           ;; def=FStar.FiniteSet.Base.fst(112,58-112,70); use=FStar.FiniteSet.Base.fst(113,2-115,91)
           (BoxBool_proj_0
            (FStar.List.Tot.Base.mem
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x2
             x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
        :qid refinement_interpretation_Tm_refine_7eb444f65b41cc343ebb54aacf233174.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_7eb444f65b41cc343ebb54aacf233174))
    :qid refinement_interpretation_Tm_refine_7eb444f65b41cc343ebb54aacf233174))
  :named refinement_interpretation_Tm_refine_7eb444f65b41cc343ebb54aacf233174))
; haseq for Tm_refine_7eb444f65b41cc343ebb54aacf233174
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_7eb444f65b41cc343ebb54aacf233174))
   (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_7eb444f65b41cc343ebb54aacf233174))
(declare-fun Tm_refine_3fe3939cd352d746bc094e67fa0e39af (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(112,2-112,72); use=FStar.FiniteSet.Base.fst(113,2-115,91)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_3fe3939cd352d746bc094e67fa0e39af @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3fe3939cd352d746bc094e67fa0e39af @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3fe3939cd352d746bc094e67fa0e39af))
  :named refinement_kinding_Tm_refine_3fe3939cd352d746bc094e67fa0e39af))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(112,2-112,72); use=FStar.FiniteSet.Base.fst(113,2-115,91)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3fe3939cd352d746bc094e67fa0e39af @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(112,14-112,70); use=FStar.FiniteSet.Base.fst(113,2-115,91)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.FiniteSet.Base.fst(112,24-112,70); use=FStar.FiniteSet.Base.fst(113,2-115,91)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(112,24-112,36); use=FStar.FiniteSet.Base.fst(113,2-115,91)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x1))
          ;; def=FStar.FiniteSet.Base.fst(112,42-112,70); use=FStar.FiniteSet.Base.fst(113,2-115,91)
          (and
           ;; def=FStar.FiniteSet.Base.fst(112,42-112,54); use=FStar.FiniteSet.Base.fst(113,2-115,91)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x2))
           ;; def=FStar.FiniteSet.Base.fst(112,58-112,70); use=FStar.FiniteSet.Base.fst(113,2-115,91)
           (BoxBool_proj_0
            (FStar.List.Tot.Base.mem
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x3
             x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
        :qid refinement_interpretation_Tm_refine_3fe3939cd352d746bc094e67fa0e39af.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3fe3939cd352d746bc094e67fa0e39af @x2)))
    :qid refinement_interpretation_Tm_refine_3fe3939cd352d746bc094e67fa0e39af))
  :named refinement_interpretation_Tm_refine_3fe3939cd352d746bc094e67fa0e39af))
; haseq for Tm_refine_3fe3939cd352d746bc094e67fa0e39af
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(112,2-112,72); use=FStar.FiniteSet.Base.fst(113,2-115,91)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3fe3939cd352d746bc094e67fa0e39af @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3fe3939cd352d746bc094e67fa0e39af @x0))))
    :qid haseqTm_refine_3fe3939cd352d746bc094e67fa0e39af))
  :named haseqTm_refine_3fe3939cd352d746bc094e67fa0e39af))



; Encoding query formula : forall (k:
;   Prims.pure_post (zs:
;       Prims.list a
;         { forall (z: a).
;             FStar.List.Tot.Base.mem z zs <==>
;             FStar.List.Tot.Base.mem z xs /\ FStar.List.Tot.Base.mem z ys })).
;   (forall (x:
;       zs:
;       Prims.list a
;         { forall (z: a).
;             FStar.List.Tot.Base.mem z zs <==>
;             FStar.List.Tot.Base.mem z xs /\ FStar.List.Tot.Base.mem z ys }).
;       {:pattern Prims.guard_free (k x)}
;       k x) ==>
;   (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;   (xs == [] ==>
;     (forall (z: a).
;         FStar.List.Tot.Base.mem z [] <==>
;         FStar.List.Tot.Base.mem z xs /\ FStar.List.Tot.Base.mem z ys)) /\
;   (~(Nil? xs) ==>
;     (forall (b: a) (b: Prims.list a).
;         xs == b :: b ==>
;         (a << a \/ (b << xs \/ b === xs /\ ys << ys)) /\
;         (forall (any_result: Prims.list a).
;             ys == any_result ==>
;             (forall (any_result:
;                 zs:
;                 Prims.list a
;                   { forall (z: a).
;                       FStar.List.Tot.Base.mem z zs <==>
;                       FStar.List.Tot.Base.mem z b /\ FStar.List.Tot.Base.mem z ys }).
;                 FStar.FiniteSet.Base.intersect_lists b ys == any_result ==>
;                 (forall (k:
;                     Prims.pure_post (zs:
;                         Prims.list a
;                           { forall (z: a).
;                               FStar.List.Tot.Base.mem z zs <==>
;                               FStar.List.Tot.Base.mem z xs /\ FStar.List.Tot.Base.mem z ys })).
;                     (forall (x:
;                         zs:
;                         Prims.list a
;                           { forall (z: a).
;                               FStar.List.Tot.Base.mem z zs <==>
;                               FStar.List.Tot.Base.mem z xs /\ FStar.List.Tot.Base.mem z ys }).
;                         {:pattern Prims.guard_free (k x)}
;                         k x) ==>
;                     (FStar.List.Tot.Base.mem b ys == true ==>
;                       (forall (z: a).
;                           FStar.List.Tot.Base.mem z (b :: any_result) <==>
;                           FStar.List.Tot.Base.mem z xs /\ FStar.List.Tot.Base.mem z ys)) /\
;                     (~(FStar.List.Tot.Base.mem b ys = true) ==>
;                       (forall (b: Prims.bool).
;                           FStar.List.Tot.Base.mem b ys == b ==>
;                           (forall (z: a).
;                               FStar.List.Tot.Base.mem z any_result <==>
;                               FStar.List.Tot.Base.mem z b /\ FStar.List.Tot.Base.mem z ys) ==>
;                           (forall (z: a).
;                               FStar.List.Tot.Base.mem z any_result <==>
;                               FStar.List.Tot.Base.mem z xs /\ FStar.List.Tot.Base.mem z ys))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec intersect_lists’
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
       (HasType @x0 (Prims.pure_post U_zero Tm_refine_7eb444f65b41cc343ebb54aacf233174))
       ;; def=Prims.fst(368,29-368,90); use=FStar.FiniteSet.Base.fst(113,2-115,91)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(113,2-115,91)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(113,2-115,91)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(113,2-115,91)
      (and
       (implies
        ;; def=FStar.FiniteSet.Base.fst(111,38-111,40); use=FStar.FiniteSet.Base.fst(113,8-113,10)
        (and
         ;; def=FStar.FiniteSet.Base.fst(111,38-111,40); use=FStar.FiniteSet.Base.fst(113,8-113,10)
         (not
          ;; def=FStar.FiniteSet.Base.fst(111,38-111,40); use=FStar.FiniteSet.Base.fst(113,8-113,10)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1)))
         ;; def=FStar.FiniteSet.Base.fst(111,38-111,40); use=FStar.FiniteSet.Base.fst(113,8-113,10)
         (not
          ;; def=FStar.FiniteSet.Base.fst(111,38-111,40); use=FStar.FiniteSet.Base.fst(113,8-113,10)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1))))
        label_1)
       (implies
        ;; def=FStar.FiniteSet.Base.fst(111,38-114,6); use=FStar.FiniteSet.Base.fst(113,8-114,6)
        (=
         x_b7e5de572d8603e64ece0cd9fa03750b_1
         (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.FiniteSet.Base.fst(112,14-112,70); use=FStar.FiniteSet.Base.fst(114,10-114,12)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=FStar.FiniteSet.Base.fst(112,24-112,70); use=FStar.FiniteSet.Base.fst(114,10-114,12)
           (or
            label_2
            ;; def=FStar.FiniteSet.Base.fst(112,24-112,70); use=FStar.FiniteSet.Base.fst(114,10-114,12)
            (iff
             ;; def=FStar.FiniteSet.Base.fst(112,24-112,36); use=FStar.FiniteSet.Base.fst(114,10-114,12)
             (BoxBool_proj_0
              (FStar.List.Tot.Base.mem
               x_9cd1733a5204f989dbb2f01d5984df93_0
               @x1
               (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
             ;; def=FStar.FiniteSet.Base.fst(112,42-112,70); use=FStar.FiniteSet.Base.fst(114,10-114,12)
             (and
              ;; def=FStar.FiniteSet.Base.fst(112,42-112,54); use=FStar.FiniteSet.Base.fst(114,10-114,12)
              (BoxBool_proj_0
               (FStar.List.Tot.Base.mem
                x_9cd1733a5204f989dbb2f01d5984df93_0
                @x1
                x_b7e5de572d8603e64ece0cd9fa03750b_1))
              ;; def=FStar.FiniteSet.Base.fst(112,58-112,70); use=FStar.FiniteSet.Base.fst(114,10-114,12)
              (BoxBool_proj_0
               (FStar.List.Tot.Base.mem
                x_9cd1733a5204f989dbb2f01d5984df93_0
                @x1
                x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
          :qid @query.2)))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.FiniteSet.Base.fst(113,2-115,91)
        (not
         ;; def=FStar.FiniteSet.Base.fst(111,38-111,40); use=FStar.FiniteSet.Base.fst(113,8-113,10)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b7e5de572d8603e64ece0cd9fa03750b_1)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(113,2-115,91)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(113,2-115,91)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.FiniteSet.Base.fst(111,38-115,12); use=FStar.FiniteSet.Base.fst(113,8-115,12)
               (=
                x_b7e5de572d8603e64ece0cd9fa03750b_1
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(113,2-115,91)
              (and
               ;; def=FStar.FiniteSet.Base.fst(111,26-115,91); use=FStar.FiniteSet.Base.fst(115,45-115,47)
               (or
                label_3
                ;; def=FStar.FiniteSet.Base.fst(113,2-115,91); use=FStar.FiniteSet.Base.fst(115,45-115,47)
                (Valid
                 ;; def=FStar.FiniteSet.Base.fst(113,2-115,91); use=FStar.FiniteSet.Base.fst(115,45-115,47)
                 (Prims.precedes
                  (U_succ U_zero)
                  (U_succ U_zero)
                  Prims.eqtype
                  Prims.eqtype
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_9cd1733a5204f989dbb2f01d5984df93_0))
                ;; def=FStar.FiniteSet.Base.fst(113,2-115,91); use=FStar.FiniteSet.Base.fst(115,45-115,47)
                (Valid
                 ;; def=FStar.FiniteSet.Base.fst(113,2-115,91); use=FStar.FiniteSet.Base.fst(115,45-115,47)
                 (Prims.precedes
                  U_zero
                  U_zero
                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                  @x2
                  x_b7e5de572d8603e64ece0cd9fa03750b_1))
                ;; def=FStar.FiniteSet.Base.fst(111,38-115,91); use=FStar.FiniteSet.Base.fst(115,45-115,47)
                (and
                 ;; def=FStar.FiniteSet.Base.fst(111,38-111,40); use=FStar.FiniteSet.Base.fst(115,45-115,47)
                 (Valid
                  ;; def=FStar.FiniteSet.Base.fst(111,38-111,40); use=FStar.FiniteSet.Base.fst(115,45-115,47)
                  (Prims.op_Equals_Equals_Equals
                   U_zero
                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                   @x2
                   x_b7e5de572d8603e64ece0cd9fa03750b_1))
                 ;; def=FStar.FiniteSet.Base.fst(113,2-115,91); use=FStar.FiniteSet.Base.fst(115,45-115,47)
                 (Valid
                  ;; def=FStar.FiniteSet.Base.fst(113,2-115,91); use=FStar.FiniteSet.Base.fst(115,45-115,47)
                  (Prims.precedes
                   U_zero
                   U_zero
                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                   x_b7e5de572d8603e64ece0cd9fa03750b_2
                   x_b7e5de572d8603e64ece0cd9fa03750b_2))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(113,2-115,91)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                   ;; def=FStar.FiniteSet.Base.fst(111,51-111,53); use=FStar.FiniteSet.Base.fst(113,2-115,91)
                   (= x_b7e5de572d8603e64ece0cd9fa03750b_2 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(113,2-115,91)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Tm_refine_3fe3939cd352d746bc094e67fa0e39af @x2))
                      ;; def=FStar.FiniteSet.Base.fst(115,20-115,47); use=FStar.FiniteSet.Base.fst(115,20-115,47)
                      (=
                       (FStar.FiniteSet.Base.intersect_lists
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        @x2
                        x_b7e5de572d8603e64ece0cd9fa03750b_2)
                       @x4))
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType
                          @x5
                          (Prims.pure_post U_zero Tm_refine_7eb444f65b41cc343ebb54aacf233174))
                         ;; def=Prims.fst(368,29-368,90); use=FStar.FiniteSet.Base.fst(113,2-115,91)
                         (forall ((@x6 Term))
                          (! ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(113,2-115,91)
                           (Valid
                            ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(113,2-115,91)
                            (ApplyTT @x5 @x6))
                           :pattern ((ApplyTT @x5 @x6))
                           :qid @query.8)))
                        ;; def=Prims.fst(355,2-355,39); use=FStar.FiniteSet.Base.fst(113,2-115,91)
                        (and
                         (implies
                          ;; def=FStar.FiniteSet.Base.fst(115,54-115,67); use=FStar.FiniteSet.Base.fst(115,54-115,67)
                          (=
                           (FStar.List.Tot.Base.mem
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            @x1
                            x_b7e5de572d8603e64ece0cd9fa03750b_2)
                           (BoxBool true))
                          ;; def=FStar.FiniteSet.Base.fst(112,14-112,70); use=FStar.FiniteSet.Base.fst(115,73-115,82)
                          (forall ((@x6 Term))
                           (! (implies
                             (HasType @x6 x_9cd1733a5204f989dbb2f01d5984df93_0)
                             ;; def=FStar.FiniteSet.Base.fst(112,24-112,70); use=FStar.FiniteSet.Base.fst(115,73-115,82)
                             (or
                              label_4
                              ;; def=FStar.FiniteSet.Base.fst(112,24-112,70); use=FStar.FiniteSet.Base.fst(115,73-115,82)
                              (iff
                               ;; def=FStar.FiniteSet.Base.fst(112,24-112,36); use=FStar.FiniteSet.Base.fst(115,73-115,82)
                               (BoxBool_proj_0
                                (FStar.List.Tot.Base.mem
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 @x6
                                 (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x4)))
                               ;; def=FStar.FiniteSet.Base.fst(112,42-112,70); use=FStar.FiniteSet.Base.fst(115,73-115,82)
                               (and
                                ;; def=FStar.FiniteSet.Base.fst(112,42-112,54); use=FStar.FiniteSet.Base.fst(115,73-115,82)
                                (BoxBool_proj_0
                                 (FStar.List.Tot.Base.mem
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x6
                                  x_b7e5de572d8603e64ece0cd9fa03750b_1))
                                ;; def=FStar.FiniteSet.Base.fst(112,58-112,70); use=FStar.FiniteSet.Base.fst(115,73-115,82)
                                (BoxBool_proj_0
                                 (FStar.List.Tot.Base.mem
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x6
                                  x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
                            :qid @query.9)))
                         (implies
                          ;; def=Prims.fst(355,19-355,21); use=FStar.FiniteSet.Base.fst(113,2-115,91)
                          (not
                           ;; def=FStar.FiniteSet.Base.fst(115,54-115,67); use=FStar.FiniteSet.Base.fst(115,54-115,67)
                           (=
                            (FStar.List.Tot.Base.mem
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             @x1
                             x_b7e5de572d8603e64ece0cd9fa03750b_2)
                            (BoxBool true)))
                          ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(113,2-115,91)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.bool)
                              ;; def=FStar.FiniteSet.Base.fst(115,54-115,91); use=FStar.FiniteSet.Base.fst(115,54-115,91)
                              (=
                               (FStar.List.Tot.Base.mem
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                @x1
                                x_b7e5de572d8603e64ece0cd9fa03750b_2)
                               @x6)
                              ;; def=FStar.FiniteSet.Base.fst(112,14-112,70); use=FStar.FiniteSet.Base.fst(115,88-115,91)
                              (forall ((@x7 Term))
                               (! (implies
                                 (HasType @x7 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                 ;; def=FStar.FiniteSet.Base.fst(112,24-112,70); use=FStar.FiniteSet.Base.fst(115,88-115,91)
                                 (iff
                                  ;; def=FStar.FiniteSet.Base.fst(112,24-112,36); use=FStar.FiniteSet.Base.fst(115,88-115,91)
                                  (BoxBool_proj_0
                                   (FStar.List.Tot.Base.mem
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x7
                                    @x4))
                                  ;; def=FStar.FiniteSet.Base.fst(112,42-112,70); use=FStar.FiniteSet.Base.fst(115,88-115,91)
                                  (and
                                   ;; def=FStar.FiniteSet.Base.fst(112,42-112,54); use=FStar.FiniteSet.Base.fst(115,88-115,91)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     @x2))
                                   ;; def=FStar.FiniteSet.Base.fst(112,58-112,70); use=FStar.FiniteSet.Base.fst(115,88-115,91)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
                                :qid @query.11)))
                             ;; def=FStar.FiniteSet.Base.fst(112,14-112,70); use=FStar.FiniteSet.Base.fst(115,88-115,91)
                             (forall ((@x7 Term))
                              (! (implies
                                (HasType @x7 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                ;; def=FStar.FiniteSet.Base.fst(112,24-112,70); use=FStar.FiniteSet.Base.fst(115,88-115,91)
                                (or
                                 label_5
                                 ;; def=FStar.FiniteSet.Base.fst(112,24-112,70); use=FStar.FiniteSet.Base.fst(115,88-115,91)
                                 (iff
                                  ;; def=FStar.FiniteSet.Base.fst(112,24-112,36); use=FStar.FiniteSet.Base.fst(115,88-115,91)
                                  (BoxBool_proj_0
                                   (FStar.List.Tot.Base.mem
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x7
                                    @x4))
                                  ;; def=FStar.FiniteSet.Base.fst(112,42-112,70); use=FStar.FiniteSet.Base.fst(115,88-115,91)
                                  (and
                                   ;; def=FStar.FiniteSet.Base.fst(112,42-112,54); use=FStar.FiniteSet.Base.fst(115,88-115,91)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     x_b7e5de572d8603e64ece0cd9fa03750b_1))
                                   ;; def=FStar.FiniteSet.Base.fst(112,58-112,70); use=FStar.FiniteSet.Base.fst(115,88-115,91)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
                               :qid @query.12)))
                            :qid @query.10)))))
                       :qid @query.7)))
                    :qid @query.6)))
                 :qid @query.5))))
             :qid @query.4)))
          :qid @query.3)))))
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

; QUERY ID: (FStar.FiniteSet.Base.intersect_lists, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.intersect_lists (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.intersect_lists.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 (Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.FiniteSet.Base.intersect_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(111,8-111,23); use=FStar.FiniteSet.Base.fst(111,8-111,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.intersect_lists @x0 @x1 @x2)
     (FStar.FiniteSet.Base.intersect_lists.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.FiniteSet.Base.intersect_lists @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.FiniteSet.Base.intersect_lists.fuel_instrumented))
  :named @fuel_correspondence_FStar.FiniteSet.Base.intersect_lists.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.FiniteSet.Base.intersect_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(111,8-111,23); use=FStar.FiniteSet.Base.fst(111,8-111,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FiniteSet.Base.intersect_lists.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.FiniteSet.Base.intersect_lists.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.FiniteSet.Base.intersect_lists.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.FiniteSet.Base.intersect_lists.fuel_instrumented))
  :named @fuel_irrelevance_FStar.FiniteSet.Base.intersect_lists.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.FiniteSet.Base.intersect_lists
;;; Fact-ids: Name FStar.FiniteSet.Base.intersect_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(111,8-111,23); use=FStar.FiniteSet.Base.fst(111,8-111,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Prims.list U_zero @x1))
      (HasType @x3 (Prims.list U_zero @x1)))
     (=
      (FStar.FiniteSet.Base.intersect_lists.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x2))
       (ite
        (is-Prims.Nil @lb4)
        (Prims.Nil U_zero @x1)
        (ite
         (is-Prims.Cons @lb4)
         (let ((@lb5 (FStar.List.Tot.Base.mem @x1 (Prims.Cons_@hd @lb4) @x3)))
          (ite
           (= @lb5 (BoxBool true))
           (Prims.Cons
            U_zero
            @x1
            (Prims.Cons_@hd @lb4)
            (FStar.FiniteSet.Base.intersect_lists.fuel_instrumented
             @u0
             @x1
             (Prims.Cons_@tl @lb4)
             @x3))
           (FStar.FiniteSet.Base.intersect_lists.fuel_instrumented @u0 @x1 (Prims.Cons_@tl @lb4) @x3)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.FiniteSet.Base.intersect_lists.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.FiniteSet.Base.intersect_lists.fuel_instrumented))
  :named equation_with_fuel_FStar.FiniteSet.Base.intersect_lists.fuel_instrumented))
; haseq for Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957
;;; Fact-ids: Name FStar.FiniteSet.Base.intersect_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(112,2-112,72); use=FStar.FiniteSet.Base.fst(112,2-112,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x0 @x1 @x2))))
    :qid haseqTm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
  :named haseqTm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
; refinement_interpretation
;;; Fact-ids: Name FStar.FiniteSet.Base.intersect_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(112,2-112,72); use=FStar.FiniteSet.Base.fst(112,2-112,72)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(112,14-112,70); use=FStar.FiniteSet.Base.fst(112,14-112,70)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=FStar.FiniteSet.Base.fst(112,24-112,70); use=FStar.FiniteSet.Base.fst(112,24-112,70)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(112,24-112,36); use=FStar.FiniteSet.Base.fst(112,24-112,36)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x1))
          ;; def=FStar.FiniteSet.Base.fst(112,42-112,70); use=FStar.FiniteSet.Base.fst(112,42-112,70)
          (and
           ;; def=FStar.FiniteSet.Base.fst(112,42-112,54); use=FStar.FiniteSet.Base.fst(112,42-112,54)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x3))
           ;; def=FStar.FiniteSet.Base.fst(112,58-112,70); use=FStar.FiniteSet.Base.fst(112,58-112,70)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x4)))))
        :qid refinement_interpretation_Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
  :named refinement_interpretation_Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
; refinement kinding
;;; Fact-ids: Name FStar.FiniteSet.Base.intersect_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(112,2-112,72); use=FStar.FiniteSet.Base.fst(112,2-112,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
  :named refinement_kinding_Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.FiniteSet.Base.intersect_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(111,8-111,23); use=FStar.FiniteSet.Base.fst(111,8-111,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Prims.list U_zero @x1))
      (HasType @x3 (Prims.list U_zero @x1)))
     (HasType
      (FStar.FiniteSet.Base.intersect_lists.fuel_instrumented @u0 @x1 @x2 @x3)
      (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x1 @x2 @x3)))
    :pattern ((FStar.FiniteSet.Base.intersect_lists.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.FiniteSet.Base.intersect_lists.fuel_instrumented))
  :named token_correspondence_FStar.FiniteSet.Base.intersect_lists.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersect_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(111,8-111,23); use=FStar.FiniteSet.Base.fst(111,8-111,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Prims.list U_zero @x0))
      (HasType @x2 (Prims.list U_zero @x0)))
     (HasType
      (FStar.FiniteSet.Base.intersect_lists @x0 @x1 @x2)
      (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x0 @x1 @x2)))
    :pattern ((FStar.FiniteSet.Base.intersect_lists @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.intersect_lists))
  :named typing_FStar.FiniteSet.Base.intersect_lists))
(push) ;; push{1
(declare-fun label_1 () Bool)



(declare-fun Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe (Term Term Term) Term)
; typing_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(118,32-118,44); use=FStar.FiniteSet.Base.fst(118,2-118,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x0 @x1 @x2)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x0 @x1 @x2))
    :qid typing_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe))
  :named typing_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe))
; interpretation_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(118,32-118,44); use=FStar.FiniteSet.Base.fst(118,2-118,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x1 @x2 @x3) @x0)
     (Prims.op_AmpAmp (ApplyTT @x2 @x0) (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe))
  :named interpretation_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe))
; Encoding query formula : forall (a: Prims.eqtype) (s1: FStar.FiniteSet.Base.set a) (s2: FStar.FiniteSet.Base.set a).
;   (* - Could not prove post-condition *)
;   FStar.FiniteSet.Base.has_elements (FStar.FunctionalExtensionality.on_domain a
;         (fun x -> s1 x && s2 x))
;     (FStar.FiniteSet.Base.intersect_lists (FStar.FiniteSet.Base.set_as_list s1)
;         (FStar.FiniteSet.Base.set_as_list s2))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intersection’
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
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(118,2-118,11)
      (or
       label_1
       ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(118,2-118,11)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(118,2-118,11)
        (FStar.FiniteSet.Base.has_elements
         @x0
         (FStar.FunctionalExtensionality.on_domain
          U_zero
          U_zero
          @x0
          (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
          (Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x0 @x1 @x2))
         (FStar.FiniteSet.Base.intersect_lists
          @x0
          (FStar.FiniteSet.Base.set_as_list @x0 @x1)
          (FStar.FiniteSet.Base.set_as_list @x0 @x2))))))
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

; QUERY ID: (FStar.FiniteSet.Base.intersection, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; xs : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_1 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_1
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_1))
; ys : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_2 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_2
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_2))
(declare-fun Tm_refine_38ab3c47478d8be53664cc6719983213 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(124,27-128,92); use=FStar.FiniteSet.Base.fst(124,27-128,92)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_38ab3c47478d8be53664cc6719983213))
  :named refinement_kinding_Tm_refine_38ab3c47478d8be53664cc6719983213))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(124,27-128,92); use=FStar.FiniteSet.Base.fst(124,27-128,92)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(124,27-128,92); use=FStar.FiniteSet.Base.fst(124,27-128,92)
      ;; def=FStar.FiniteSet.Base.fst(124,27-128,92); use=FStar.FiniteSet.Base.fst(124,27-128,92)
      (or
       ;; def=FStar.FiniteSet.Base.fst(126,2-128,92); use=FStar.FiniteSet.Base.fst(126,2-128,92)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(126,2-128,92); use=FStar.FiniteSet.Base.fst(126,2-128,92)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.FiniteSet.Base.fst(124,27-128,92); use=FStar.FiniteSet.Base.fst(124,27-128,92)
       (and
        ;; def=FStar.FiniteSet.Base.fst(124,27-124,28); use=FStar.FiniteSet.Base.fst(124,27-124,28)
        (Valid
         ;; def=FStar.FiniteSet.Base.fst(124,27-124,28); use=FStar.FiniteSet.Base.fst(124,27-124,28)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.FiniteSet.Base.fst(124,39-128,92); use=FStar.FiniteSet.Base.fst(124,39-128,92)
        (or
         ;; def=FStar.FiniteSet.Base.fst(126,2-128,92); use=FStar.FiniteSet.Base.fst(126,2-128,92)
         (Valid
          ;; def=FStar.FiniteSet.Base.fst(126,2-128,92); use=FStar.FiniteSet.Base.fst(126,2-128,92)
          (Prims.precedes
           U_zero
           U_zero
           (Prims.list U_zero @x2)
           (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x3
           x_b7e5de572d8603e64ece0cd9fa03750b_1))
         ;; def=FStar.FiniteSet.Base.fst(124,39-128,92); use=FStar.FiniteSet.Base.fst(124,39-128,92)
         (and
          ;; def=FStar.FiniteSet.Base.fst(124,39-124,41); use=FStar.FiniteSet.Base.fst(124,39-124,41)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(124,39-124,41); use=FStar.FiniteSet.Base.fst(124,39-124,41)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x3
            x_b7e5de572d8603e64ece0cd9fa03750b_1))
          ;; def=FStar.FiniteSet.Base.fst(126,2-128,92); use=FStar.FiniteSet.Base.fst(126,2-128,92)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(126,2-128,92); use=FStar.FiniteSet.Base.fst(126,2-128,92)
           (Prims.precedes
            U_zero
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x1
            x_b7e5de572d8603e64ece0cd9fa03750b_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_38ab3c47478d8be53664cc6719983213))
  :named refinement_interpretation_Tm_refine_38ab3c47478d8be53664cc6719983213))
; haseq for Tm_refine_38ab3c47478d8be53664cc6719983213
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(124,27-128,92); use=FStar.FiniteSet.Base.fst(124,27-128,92)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1))))
    :qid haseqTm_refine_38ab3c47478d8be53664cc6719983213))
  :named haseqTm_refine_38ab3c47478d8be53664cc6719983213))
(declare-fun FStar.FiniteSet.Base.difference_lists (Term Term Term) Term)

(declare-fun Tm_refine_891dcd33b24a868e30cc4313b9584bd3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(125,2-125,75); use=FStar.FiniteSet.Base.fst(125,2-125,75)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_891dcd33b24a868e30cc4313b9584bd3))
  :named refinement_kinding_Tm_refine_891dcd33b24a868e30cc4313b9584bd3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(125,2-125,75); use=FStar.FiniteSet.Base.fst(125,2-125,75)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(125,14-125,73); use=FStar.FiniteSet.Base.fst(125,14-125,73)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=FStar.FiniteSet.Base.fst(125,24-125,73); use=FStar.FiniteSet.Base.fst(125,24-125,73)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(125,24-125,36); use=FStar.FiniteSet.Base.fst(125,24-125,36)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x1))
          ;; def=FStar.FiniteSet.Base.fst(125,42-125,73); use=FStar.FiniteSet.Base.fst(125,42-125,73)
          (and
           ;; def=FStar.FiniteSet.Base.fst(125,42-125,54); use=FStar.FiniteSet.Base.fst(125,42-125,54)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x3))
           ;; def=FStar.FiniteSet.Base.fst(125,58-125,73); use=FStar.FiniteSet.Base.fst(125,58-125,73)
           (not
            ;; def=FStar.FiniteSet.Base.fst(125,59-125,73); use=FStar.FiniteSet.Base.fst(125,59-125,73)
            (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x4))))))
        :qid refinement_interpretation_Tm_refine_891dcd33b24a868e30cc4313b9584bd3.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_891dcd33b24a868e30cc4313b9584bd3))
  :named refinement_interpretation_Tm_refine_891dcd33b24a868e30cc4313b9584bd3))
; haseq for Tm_refine_891dcd33b24a868e30cc4313b9584bd3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(125,2-125,75); use=FStar.FiniteSet.Base.fst(125,2-125,75)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x0 @x1 @x2))))
    :qid haseqTm_refine_891dcd33b24a868e30cc4313b9584bd3))
  :named haseqTm_refine_891dcd33b24a868e30cc4313b9584bd3))
; xs: list a -> ys: list a {a << a \/ a === a /\ (xs << xs \/ xs === xs /\ ys << ys)}   -> zs: list a {forall (z: a). FLT.mem z zs <==> FLT.mem z xs /\ ~(FLT.mem z ys)}
(declare-fun Tm_arrow_a855fea0d42d70e57333955756a574ae () Term)
; kinding_Tm_arrow_a855fea0d42d70e57333955756a574ae
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_a855fea0d42d70e57333955756a574ae (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_a855fea0d42d70e57333955756a574ae))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(124,27-128,92); use=FStar.FiniteSet.Base.fst(124,27-128,92)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_a855fea0d42d70e57333955756a574ae)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_a855fea0d42d70e57333955756a574ae))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_a855fea0d42d70e57333955756a574ae))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_a855fea0d42d70e57333955756a574ae))
; interpretation_Tm_arrow_a855fea0d42d70e57333955756a574ae
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(124,27-128,92); use=FStar.FiniteSet.Base.fst(124,27-128,92)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_a855fea0d42d70e57333955756a574ae)
     (and
      ;; def=FStar.FiniteSet.Base.fst(124,27-128,92); use=FStar.FiniteSet.Base.fst(124,27-128,92)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Prims.list U_zero @x1))
          (HasType @x3 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_a855fea0d42d70e57333955756a574ae.1))
      (IsTotFun @x0)
      ;; def=FStar.FiniteSet.Base.fst(124,27-128,92); use=FStar.FiniteSet.Base.fst(124,27-128,92)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_a855fea0d42d70e57333955756a574ae.2))
      ;; def=FStar.FiniteSet.Base.fst(124,27-128,92); use=FStar.FiniteSet.Base.fst(124,27-128,92)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (Prims.list U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_a855fea0d42d70e57333955756a574ae.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_a855fea0d42d70e57333955756a574ae))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_a855fea0d42d70e57333955756a574ae))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_a855fea0d42d70e57333955756a574ae))
(declare-fun FStar.FiniteSet.Base.difference_lists@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(124,8-124,24); use=FStar.FiniteSet.Base.fst(124,8-124,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.FiniteSet.Base.difference_lists@tok @x0) @x1) @x2)
     (FStar.FiniteSet.Base.difference_lists @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.FiniteSet.Base.difference_lists@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.FiniteSet.Base.difference_lists))
  :named token_correspondence_FStar.FiniteSet.Base.difference_lists))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(124,8-124,24); use=FStar.FiniteSet.Base.fst(124,8-124,24)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType FStar.FiniteSet.Base.difference_lists@tok Tm_arrow_a855fea0d42d70e57333955756a574ae))
     ;; def=FStar.FiniteSet.Base.fst(124,8-124,24); use=FStar.FiniteSet.Base.fst(124,8-124,24)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.FiniteSet.Base.difference_lists@tok @x1) @x2) @x3)
        (FStar.FiniteSet.Base.difference_lists @x1 @x2 @x3))
       :pattern ((FStar.FiniteSet.Base.difference_lists @x1 @x2 @x3))
       :qid function_token_typing_FStar.FiniteSet.Base.difference_lists.1)))
    :pattern ((ApplyTT @x0 FStar.FiniteSet.Base.difference_lists@tok))
    :qid function_token_typing_FStar.FiniteSet.Base.difference_lists))
  :named function_token_typing_FStar.FiniteSet.Base.difference_lists))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(124,8-124,24); use=FStar.FiniteSet.Base.fst(124,8-124,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Prims.list U_zero @x0))
      (HasType @x2 (Tm_refine_38ab3c47478d8be53664cc6719983213 @x0 @x1)))
     (HasType
      (FStar.FiniteSet.Base.difference_lists @x0 @x1 @x2)
      (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x0 @x1 @x2)))
    :pattern ((FStar.FiniteSet.Base.difference_lists @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.difference_lists))
  :named typing_FStar.FiniteSet.Base.difference_lists))
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7957071a6765c2661cf7ee6e7ae29688 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_7957071a6765c2661cf7ee6e7ae29688 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_7957071a6765c2661cf7ee6e7ae29688))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(125,2-125,75); use=FStar.FiniteSet.Base.fst(126,2-128,92)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_7957071a6765c2661cf7ee6e7ae29688)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(125,14-125,73); use=FStar.FiniteSet.Base.fst(126,2-128,92)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.FiniteSet.Base.fst(125,24-125,73); use=FStar.FiniteSet.Base.fst(126,2-128,92)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(125,24-125,36); use=FStar.FiniteSet.Base.fst(126,2-128,92)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x1))
          ;; def=FStar.FiniteSet.Base.fst(125,42-125,73); use=FStar.FiniteSet.Base.fst(126,2-128,92)
          (and
           ;; def=FStar.FiniteSet.Base.fst(125,42-125,54); use=FStar.FiniteSet.Base.fst(126,2-128,92)
           (BoxBool_proj_0
            (FStar.List.Tot.Base.mem
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x2
             x_b7e5de572d8603e64ece0cd9fa03750b_1))
           ;; def=FStar.FiniteSet.Base.fst(125,58-125,73); use=FStar.FiniteSet.Base.fst(126,2-128,92)
           (not
            ;; def=FStar.FiniteSet.Base.fst(125,59-125,73); use=FStar.FiniteSet.Base.fst(126,2-128,92)
            (BoxBool_proj_0
             (FStar.List.Tot.Base.mem
              x_9cd1733a5204f989dbb2f01d5984df93_0
              @x2
              x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
        :qid refinement_interpretation_Tm_refine_7957071a6765c2661cf7ee6e7ae29688.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_7957071a6765c2661cf7ee6e7ae29688))
    :qid refinement_interpretation_Tm_refine_7957071a6765c2661cf7ee6e7ae29688))
  :named refinement_interpretation_Tm_refine_7957071a6765c2661cf7ee6e7ae29688))
; haseq for Tm_refine_7957071a6765c2661cf7ee6e7ae29688
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_7957071a6765c2661cf7ee6e7ae29688))
   (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_7957071a6765c2661cf7ee6e7ae29688))
(declare-fun Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(125,2-125,75); use=FStar.FiniteSet.Base.fst(126,2-128,92)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9))
  :named refinement_kinding_Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(125,2-125,75); use=FStar.FiniteSet.Base.fst(126,2-128,92)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(125,14-125,73); use=FStar.FiniteSet.Base.fst(126,2-128,92)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.FiniteSet.Base.fst(125,24-125,73); use=FStar.FiniteSet.Base.fst(126,2-128,92)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(125,24-125,36); use=FStar.FiniteSet.Base.fst(126,2-128,92)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x1))
          ;; def=FStar.FiniteSet.Base.fst(125,42-125,73); use=FStar.FiniteSet.Base.fst(126,2-128,92)
          (and
           ;; def=FStar.FiniteSet.Base.fst(125,42-125,54); use=FStar.FiniteSet.Base.fst(126,2-128,92)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x2))
           ;; def=FStar.FiniteSet.Base.fst(125,58-125,73); use=FStar.FiniteSet.Base.fst(126,2-128,92)
           (not
            ;; def=FStar.FiniteSet.Base.fst(125,59-125,73); use=FStar.FiniteSet.Base.fst(126,2-128,92)
            (BoxBool_proj_0
             (FStar.List.Tot.Base.mem
              x_9cd1733a5204f989dbb2f01d5984df93_0
              @x3
              x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
        :qid refinement_interpretation_Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9 @x2)))
    :qid refinement_interpretation_Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9))
  :named refinement_interpretation_Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9))
; haseq for Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(125,2-125,75); use=FStar.FiniteSet.Base.fst(126,2-128,92)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9 @x0))))
    :qid haseqTm_refine_c3d91d1c8cd9fea43df7cc995b5919c9))
  :named haseqTm_refine_c3d91d1c8cd9fea43df7cc995b5919c9))



; Encoding query formula : forall (k:
;   Prims.pure_post (zs:
;       Prims.list a
;         { forall (z: a).
;             FStar.List.Tot.Base.mem z zs <==>
;             FStar.List.Tot.Base.mem z xs /\ ~(FStar.List.Tot.Base.mem z ys) })).
;   (forall (x:
;       zs:
;       Prims.list a
;         { forall (z: a).
;             FStar.List.Tot.Base.mem z zs <==>
;             FStar.List.Tot.Base.mem z xs /\ ~(FStar.List.Tot.Base.mem z ys) }).
;       {:pattern Prims.guard_free (k x)}
;       k x) ==>
;   (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;   (xs == [] ==>
;     (forall (z: a).
;         FStar.List.Tot.Base.mem z [] <==>
;         FStar.List.Tot.Base.mem z xs /\ ~(FStar.List.Tot.Base.mem z ys))) /\
;   (~(Nil? xs) ==>
;     (forall (b: a) (b: Prims.list a).
;         xs == b :: b ==>
;         (a << a \/ (b << xs \/ b === xs /\ ys << ys)) /\
;         (forall (any_result: Prims.list a).
;             ys == any_result ==>
;             (forall (any_result:
;                 zs:
;                 Prims.list a
;                   { forall (z: a).
;                       FStar.List.Tot.Base.mem z zs <==>
;                       FStar.List.Tot.Base.mem z b /\ ~(FStar.List.Tot.Base.mem z ys) }).
;                 FStar.FiniteSet.Base.difference_lists b ys == any_result ==>
;                 (forall (k:
;                     Prims.pure_post (zs:
;                         Prims.list a
;                           { forall (z: a).
;                               FStar.List.Tot.Base.mem z zs <==>
;                               FStar.List.Tot.Base.mem z xs /\ ~(FStar.List.Tot.Base.mem z ys) })).
;                     (forall (x:
;                         zs:
;                         Prims.list a
;                           { forall (z: a).
;                               FStar.List.Tot.Base.mem z zs <==>
;                               FStar.List.Tot.Base.mem z xs /\ ~(FStar.List.Tot.Base.mem z ys) }).
;                         {:pattern Prims.guard_free (k x)}
;                         k x) ==>
;                     (FStar.List.Tot.Base.mem b ys == true ==>
;                       (forall (z: a).
;                           FStar.List.Tot.Base.mem z any_result <==>
;                           FStar.List.Tot.Base.mem z b /\ ~(FStar.List.Tot.Base.mem z ys)) ==>
;                       (forall (z: a).
;                           FStar.List.Tot.Base.mem z any_result <==>
;                           FStar.List.Tot.Base.mem z xs /\ ~(FStar.List.Tot.Base.mem z ys))) /\
;                     (~(FStar.List.Tot.Base.mem b ys = true) ==>
;                       (forall (b: Prims.bool).
;                           FStar.List.Tot.Base.mem b ys == b ==>
;                           (forall (z: a).
;                               FStar.List.Tot.Base.mem z (b :: any_result) <==>
;                               FStar.List.Tot.Base.mem z xs /\ ~(FStar.List.Tot.Base.mem z ys))))))))
;   )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec difference_lists’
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
       (HasType @x0 (Prims.pure_post U_zero Tm_refine_7957071a6765c2661cf7ee6e7ae29688))
       ;; def=Prims.fst(368,29-368,90); use=FStar.FiniteSet.Base.fst(126,2-128,92)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(126,2-128,92)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(126,2-128,92)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(126,2-128,92)
      (and
       (implies
        ;; def=FStar.FiniteSet.Base.fst(124,39-124,41); use=FStar.FiniteSet.Base.fst(126,8-126,10)
        (and
         ;; def=FStar.FiniteSet.Base.fst(124,39-124,41); use=FStar.FiniteSet.Base.fst(126,8-126,10)
         (not
          ;; def=FStar.FiniteSet.Base.fst(124,39-124,41); use=FStar.FiniteSet.Base.fst(126,8-126,10)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1)))
         ;; def=FStar.FiniteSet.Base.fst(124,39-124,41); use=FStar.FiniteSet.Base.fst(126,8-126,10)
         (not
          ;; def=FStar.FiniteSet.Base.fst(124,39-124,41); use=FStar.FiniteSet.Base.fst(126,8-126,10)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1))))
        label_1)
       (implies
        ;; def=FStar.FiniteSet.Base.fst(124,39-127,6); use=FStar.FiniteSet.Base.fst(126,8-127,6)
        (=
         x_b7e5de572d8603e64ece0cd9fa03750b_1
         (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.FiniteSet.Base.fst(125,14-125,73); use=FStar.FiniteSet.Base.fst(127,10-127,12)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=FStar.FiniteSet.Base.fst(125,24-125,73); use=FStar.FiniteSet.Base.fst(127,10-127,12)
           (or
            label_2
            ;; def=FStar.FiniteSet.Base.fst(125,24-125,73); use=FStar.FiniteSet.Base.fst(127,10-127,12)
            (iff
             ;; def=FStar.FiniteSet.Base.fst(125,24-125,36); use=FStar.FiniteSet.Base.fst(127,10-127,12)
             (BoxBool_proj_0
              (FStar.List.Tot.Base.mem
               x_9cd1733a5204f989dbb2f01d5984df93_0
               @x1
               (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
             ;; def=FStar.FiniteSet.Base.fst(125,42-125,73); use=FStar.FiniteSet.Base.fst(127,10-127,12)
             (and
              ;; def=FStar.FiniteSet.Base.fst(125,42-125,54); use=FStar.FiniteSet.Base.fst(127,10-127,12)
              (BoxBool_proj_0
               (FStar.List.Tot.Base.mem
                x_9cd1733a5204f989dbb2f01d5984df93_0
                @x1
                x_b7e5de572d8603e64ece0cd9fa03750b_1))
              ;; def=FStar.FiniteSet.Base.fst(125,58-125,73); use=FStar.FiniteSet.Base.fst(127,10-127,12)
              (not
               ;; def=FStar.FiniteSet.Base.fst(125,59-125,73); use=FStar.FiniteSet.Base.fst(127,10-127,12)
               (BoxBool_proj_0
                (FStar.List.Tot.Base.mem
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 @x1
                 x_b7e5de572d8603e64ece0cd9fa03750b_2)))))))
          :qid @query.2)))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.FiniteSet.Base.fst(126,2-128,92)
        (not
         ;; def=FStar.FiniteSet.Base.fst(124,39-124,41); use=FStar.FiniteSet.Base.fst(126,8-126,10)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b7e5de572d8603e64ece0cd9fa03750b_1)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(126,2-128,92)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(126,2-128,92)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.FiniteSet.Base.fst(124,39-128,12); use=FStar.FiniteSet.Base.fst(126,8-128,12)
               (=
                x_b7e5de572d8603e64ece0cd9fa03750b_1
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(126,2-128,92)
              (and
               ;; def=FStar.FiniteSet.Base.fst(124,27-128,92); use=FStar.FiniteSet.Base.fst(128,46-128,48)
               (or
                label_3
                ;; def=FStar.FiniteSet.Base.fst(126,2-128,92); use=FStar.FiniteSet.Base.fst(128,46-128,48)
                (Valid
                 ;; def=FStar.FiniteSet.Base.fst(126,2-128,92); use=FStar.FiniteSet.Base.fst(128,46-128,48)
                 (Prims.precedes
                  (U_succ U_zero)
                  (U_succ U_zero)
                  Prims.eqtype
                  Prims.eqtype
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_9cd1733a5204f989dbb2f01d5984df93_0))
                ;; def=FStar.FiniteSet.Base.fst(126,2-128,92); use=FStar.FiniteSet.Base.fst(128,46-128,48)
                (Valid
                 ;; def=FStar.FiniteSet.Base.fst(126,2-128,92); use=FStar.FiniteSet.Base.fst(128,46-128,48)
                 (Prims.precedes
                  U_zero
                  U_zero
                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                  (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                  @x2
                  x_b7e5de572d8603e64ece0cd9fa03750b_1))
                ;; def=FStar.FiniteSet.Base.fst(124,39-128,92); use=FStar.FiniteSet.Base.fst(128,46-128,48)
                (and
                 ;; def=FStar.FiniteSet.Base.fst(124,39-124,41); use=FStar.FiniteSet.Base.fst(128,46-128,48)
                 (Valid
                  ;; def=FStar.FiniteSet.Base.fst(124,39-124,41); use=FStar.FiniteSet.Base.fst(128,46-128,48)
                  (Prims.op_Equals_Equals_Equals
                   U_zero
                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                   @x2
                   x_b7e5de572d8603e64ece0cd9fa03750b_1))
                 ;; def=FStar.FiniteSet.Base.fst(126,2-128,92); use=FStar.FiniteSet.Base.fst(128,46-128,48)
                 (Valid
                  ;; def=FStar.FiniteSet.Base.fst(126,2-128,92); use=FStar.FiniteSet.Base.fst(128,46-128,48)
                  (Prims.precedes
                   U_zero
                   U_zero
                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                   x_b7e5de572d8603e64ece0cd9fa03750b_2
                   x_b7e5de572d8603e64ece0cd9fa03750b_2))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(126,2-128,92)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                   ;; def=FStar.FiniteSet.Base.fst(124,52-124,54); use=FStar.FiniteSet.Base.fst(126,2-128,92)
                   (= x_b7e5de572d8603e64ece0cd9fa03750b_2 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(126,2-128,92)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Tm_refine_c3d91d1c8cd9fea43df7cc995b5919c9 @x2))
                      ;; def=FStar.FiniteSet.Base.fst(128,20-128,48); use=FStar.FiniteSet.Base.fst(128,20-128,48)
                      (=
                       (FStar.FiniteSet.Base.difference_lists
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        @x2
                        x_b7e5de572d8603e64ece0cd9fa03750b_2)
                       @x4))
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType
                          @x5
                          (Prims.pure_post U_zero Tm_refine_7957071a6765c2661cf7ee6e7ae29688))
                         ;; def=Prims.fst(368,29-368,90); use=FStar.FiniteSet.Base.fst(126,2-128,92)
                         (forall ((@x6 Term))
                          (! ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(126,2-128,92)
                           (Valid
                            ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(126,2-128,92)
                            (ApplyTT @x5 @x6))
                           :pattern ((ApplyTT @x5 @x6))
                           :qid @query.8)))
                        ;; def=Prims.fst(355,2-355,39); use=FStar.FiniteSet.Base.fst(126,2-128,92)
                        (and
                         (implies
                          (and
                           ;; def=FStar.FiniteSet.Base.fst(128,55-128,68); use=FStar.FiniteSet.Base.fst(128,55-128,68)
                           (=
                            (FStar.List.Tot.Base.mem
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             @x1
                             x_b7e5de572d8603e64ece0cd9fa03750b_2)
                            (BoxBool true))
                           ;; def=FStar.FiniteSet.Base.fst(125,14-125,73); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                           (forall ((@x6 Term))
                            (! (implies
                              (HasType @x6 x_9cd1733a5204f989dbb2f01d5984df93_0)
                              ;; def=FStar.FiniteSet.Base.fst(125,24-125,73); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                              (iff
                               ;; def=FStar.FiniteSet.Base.fst(125,24-125,36); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                               (BoxBool_proj_0
                                (FStar.List.Tot.Base.mem
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 @x6
                                 @x4))
                               ;; def=FStar.FiniteSet.Base.fst(125,42-125,73); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                               (and
                                ;; def=FStar.FiniteSet.Base.fst(125,42-125,54); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                                (BoxBool_proj_0
                                 (FStar.List.Tot.Base.mem
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x6
                                  @x2))
                                ;; def=FStar.FiniteSet.Base.fst(125,58-125,73); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                                (not
                                 ;; def=FStar.FiniteSet.Base.fst(125,59-125,73); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                                 (BoxBool_proj_0
                                  (FStar.List.Tot.Base.mem
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   @x6
                                   x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
                             :qid @query.9)))
                          ;; def=FStar.FiniteSet.Base.fst(125,14-125,73); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                          (forall ((@x6 Term))
                           (! (implies
                             (HasType @x6 x_9cd1733a5204f989dbb2f01d5984df93_0)
                             ;; def=FStar.FiniteSet.Base.fst(125,24-125,73); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                             (or
                              label_4
                              ;; def=FStar.FiniteSet.Base.fst(125,24-125,73); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                              (iff
                               ;; def=FStar.FiniteSet.Base.fst(125,24-125,36); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                               (BoxBool_proj_0
                                (FStar.List.Tot.Base.mem
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 @x6
                                 @x4))
                               ;; def=FStar.FiniteSet.Base.fst(125,42-125,73); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                               (and
                                ;; def=FStar.FiniteSet.Base.fst(125,42-125,54); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                                (BoxBool_proj_0
                                 (FStar.List.Tot.Base.mem
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x6
                                  x_b7e5de572d8603e64ece0cd9fa03750b_1))
                                ;; def=FStar.FiniteSet.Base.fst(125,58-125,73); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                                (not
                                 ;; def=FStar.FiniteSet.Base.fst(125,59-125,73); use=FStar.FiniteSet.Base.fst(128,74-128,77)
                                 (BoxBool_proj_0
                                  (FStar.List.Tot.Base.mem
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   @x6
                                   x_b7e5de572d8603e64ece0cd9fa03750b_2)))))))
                            :qid @query.10)))
                         (implies
                          ;; def=Prims.fst(355,19-355,21); use=FStar.FiniteSet.Base.fst(126,2-128,92)
                          (not
                           ;; def=FStar.FiniteSet.Base.fst(128,55-128,68); use=FStar.FiniteSet.Base.fst(128,55-128,68)
                           (=
                            (FStar.List.Tot.Base.mem
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             @x1
                             x_b7e5de572d8603e64ece0cd9fa03750b_2)
                            (BoxBool true)))
                          ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(126,2-128,92)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.bool)
                              ;; def=FStar.FiniteSet.Base.fst(128,55-128,92); use=FStar.FiniteSet.Base.fst(128,55-128,92)
                              (=
                               (FStar.List.Tot.Base.mem
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                @x1
                                x_b7e5de572d8603e64ece0cd9fa03750b_2)
                               @x6))
                             ;; def=FStar.FiniteSet.Base.fst(125,14-125,73); use=FStar.FiniteSet.Base.fst(128,83-128,92)
                             (forall ((@x7 Term))
                              (! (implies
                                (HasType @x7 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                ;; def=FStar.FiniteSet.Base.fst(125,24-125,73); use=FStar.FiniteSet.Base.fst(128,83-128,92)
                                (or
                                 label_5
                                 ;; def=FStar.FiniteSet.Base.fst(125,24-125,73); use=FStar.FiniteSet.Base.fst(128,83-128,92)
                                 (iff
                                  ;; def=FStar.FiniteSet.Base.fst(125,24-125,36); use=FStar.FiniteSet.Base.fst(128,83-128,92)
                                  (BoxBool_proj_0
                                   (FStar.List.Tot.Base.mem
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x7
                                    (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x4)))
                                  ;; def=FStar.FiniteSet.Base.fst(125,42-125,73); use=FStar.FiniteSet.Base.fst(128,83-128,92)
                                  (and
                                   ;; def=FStar.FiniteSet.Base.fst(125,42-125,54); use=FStar.FiniteSet.Base.fst(128,83-128,92)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     x_b7e5de572d8603e64ece0cd9fa03750b_1))
                                   ;; def=FStar.FiniteSet.Base.fst(125,58-125,73); use=FStar.FiniteSet.Base.fst(128,83-128,92)
                                   (not
                                    ;; def=FStar.FiniteSet.Base.fst(125,59-125,73); use=FStar.FiniteSet.Base.fst(128,83-128,92)
                                    (BoxBool_proj_0
                                     (FStar.List.Tot.Base.mem
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      @x7
                                      x_b7e5de572d8603e64ece0cd9fa03750b_2)))))))
                               :qid @query.12)))
                            :qid @query.11)))))
                       :qid @query.7)))
                    :qid @query.6)))
                 :qid @query.5))))
             :qid @query.4)))
          :qid @query.3)))))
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

; QUERY ID: (FStar.FiniteSet.Base.difference_lists, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.difference_lists (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.difference_lists.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun Tm_refine_891dcd33b24a868e30cc4313b9584bd3 (Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(124,8-124,24); use=FStar.FiniteSet.Base.fst(124,8-124,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.difference_lists @x0 @x1 @x2)
     (FStar.FiniteSet.Base.difference_lists.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.FiniteSet.Base.difference_lists @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.FiniteSet.Base.difference_lists.fuel_instrumented))
  :named @fuel_correspondence_FStar.FiniteSet.Base.difference_lists.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(124,8-124,24); use=FStar.FiniteSet.Base.fst(124,8-124,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FiniteSet.Base.difference_lists.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.FiniteSet.Base.difference_lists.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.FiniteSet.Base.difference_lists.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.FiniteSet.Base.difference_lists.fuel_instrumented))
  :named @fuel_irrelevance_FStar.FiniteSet.Base.difference_lists.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.FiniteSet.Base.difference_lists
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(124,8-124,24); use=FStar.FiniteSet.Base.fst(124,8-124,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Prims.list U_zero @x1))
      (HasType @x3 (Prims.list U_zero @x1)))
     (=
      (FStar.FiniteSet.Base.difference_lists.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x2))
       (ite
        (is-Prims.Nil @lb4)
        (Prims.Nil U_zero @x1)
        (ite
         (is-Prims.Cons @lb4)
         (let ((@lb5 (FStar.List.Tot.Base.mem @x1 (Prims.Cons_@hd @lb4) @x3)))
          (ite
           (= @lb5 (BoxBool true))
           (FStar.FiniteSet.Base.difference_lists.fuel_instrumented
            @u0
            @x1
            (Prims.Cons_@tl @lb4)
            @x3)
           (Prims.Cons
            U_zero
            @x1
            (Prims.Cons_@hd @lb4)
            (FStar.FiniteSet.Base.difference_lists.fuel_instrumented
             @u0
             @x1
             (Prims.Cons_@tl @lb4)
             @x3))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.FiniteSet.Base.difference_lists.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.FiniteSet.Base.difference_lists.fuel_instrumented))
  :named equation_with_fuel_FStar.FiniteSet.Base.difference_lists.fuel_instrumented))
; haseq for Tm_refine_891dcd33b24a868e30cc4313b9584bd3
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(125,2-125,75); use=FStar.FiniteSet.Base.fst(125,2-125,75)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x0 @x1 @x2))))
    :qid haseqTm_refine_891dcd33b24a868e30cc4313b9584bd3))
  :named haseqTm_refine_891dcd33b24a868e30cc4313b9584bd3))
; refinement_interpretation
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(125,2-125,75); use=FStar.FiniteSet.Base.fst(125,2-125,75)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(125,14-125,73); use=FStar.FiniteSet.Base.fst(125,14-125,73)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=FStar.FiniteSet.Base.fst(125,24-125,73); use=FStar.FiniteSet.Base.fst(125,24-125,73)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(125,24-125,36); use=FStar.FiniteSet.Base.fst(125,24-125,36)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x1))
          ;; def=FStar.FiniteSet.Base.fst(125,42-125,73); use=FStar.FiniteSet.Base.fst(125,42-125,73)
          (and
           ;; def=FStar.FiniteSet.Base.fst(125,42-125,54); use=FStar.FiniteSet.Base.fst(125,42-125,54)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x3))
           ;; def=FStar.FiniteSet.Base.fst(125,58-125,73); use=FStar.FiniteSet.Base.fst(125,58-125,73)
           (not
            ;; def=FStar.FiniteSet.Base.fst(125,59-125,73); use=FStar.FiniteSet.Base.fst(125,59-125,73)
            (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x4))))))
        :qid refinement_interpretation_Tm_refine_891dcd33b24a868e30cc4313b9584bd3.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_891dcd33b24a868e30cc4313b9584bd3))
  :named refinement_interpretation_Tm_refine_891dcd33b24a868e30cc4313b9584bd3))
; refinement kinding
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(125,2-125,75); use=FStar.FiniteSet.Base.fst(125,2-125,75)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_891dcd33b24a868e30cc4313b9584bd3))
  :named refinement_kinding_Tm_refine_891dcd33b24a868e30cc4313b9584bd3))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(124,8-124,24); use=FStar.FiniteSet.Base.fst(124,8-124,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Prims.list U_zero @x1))
      (HasType @x3 (Prims.list U_zero @x1)))
     (HasType
      (FStar.FiniteSet.Base.difference_lists.fuel_instrumented @u0 @x1 @x2 @x3)
      (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x1 @x2 @x3)))
    :pattern ((FStar.FiniteSet.Base.difference_lists.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.FiniteSet.Base.difference_lists.fuel_instrumented))
  :named token_correspondence_FStar.FiniteSet.Base.difference_lists.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(124,8-124,24); use=FStar.FiniteSet.Base.fst(124,8-124,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Prims.list U_zero @x0))
      (HasType @x2 (Prims.list U_zero @x0)))
     (HasType
      (FStar.FiniteSet.Base.difference_lists @x0 @x1 @x2)
      (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x0 @x1 @x2)))
    :pattern ((FStar.FiniteSet.Base.difference_lists @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.difference_lists))
  :named typing_FStar.FiniteSet.Base.difference_lists))
(push) ;; push{1
(declare-fun label_1 () Bool)



(declare-fun Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd (Term Term Term) Term)
; typing_Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(131,32-131,50); use=FStar.FiniteSet.Base.fst(131,2-131,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd @x0 @x1 @x2)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd @x0 @x1 @x2))
    :qid typing_Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd))
  :named typing_Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd))
; interpretation_Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(131,32-131,50); use=FStar.FiniteSet.Base.fst(131,2-131,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd @x1 @x2 @x3) @x0)
     (Prims.op_AmpAmp (ApplyTT @x2 @x0) (Prims.op_Negation (ApplyTT @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd))
  :named interpretation_Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd))
; Encoding query formula : forall (a: Prims.eqtype) (s1: FStar.FiniteSet.Base.set a) (s2: FStar.FiniteSet.Base.set a).
;   (* - Could not prove post-condition *)
;   FStar.FiniteSet.Base.has_elements (FStar.FunctionalExtensionality.on_domain a
;         (fun x -> s1 x && Prims.op_Negation (s2 x)))
;     (FStar.FiniteSet.Base.difference_lists (FStar.FiniteSet.Base.set_as_list s1)
;         (FStar.FiniteSet.Base.set_as_list s2))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let difference’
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
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(131,2-131,11)
      (or
       label_1
       ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(131,2-131,11)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(131,2-131,11)
        (FStar.FiniteSet.Base.has_elements
         @x0
         (FStar.FunctionalExtensionality.on_domain
          U_zero
          U_zero
          @x0
          (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
          (Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd @x0 @x1 @x2))
         (FStar.FiniteSet.Base.difference_lists
          @x0
          (FStar.FiniteSet.Base.set_as_list @x0 @x1)
          (FStar.FiniteSet.Base.set_as_list @x0 @x2))))))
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

; QUERY ID: (FStar.FiniteSet.Base.difference, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.__proj__Cons__item__hd (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
; haseq for Tm_refine_f360832bc8ab26c0c0b0547e2b675640
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1))))
    :qid haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,11-578,13); use=Prims.fst(578,11-578,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__hd @u0 @x1 @x2) (Prims.Cons_@hd @x2))
    :pattern ((Prims.__proj__Cons__item__hd @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@hd))
  :named proj_equation_Prims.Cons_@hd))
; refinement_interpretation
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
; refinement kinding
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
; free var typing
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,11-578,13); use=Prims.fst(578,11-578,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (Prims.__proj__Cons__item__hd @u0 @x1 @x2) @x1))
    :pattern ((Prims.__proj__Cons__item__hd @u0 @x1 @x2))
    :qid typing_Prims.__proj__Cons__item__hd))
  :named typing_Prims.__proj__Cons__item__hd))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c98c0277ea9580c9477053bc040aab5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(158,24-158,53); use=FStar.FiniteSet.Base.fst(158,24-158,53)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c98c0277ea9580c9477053bc040aab5f))
  :named refinement_kinding_Tm_refine_c98c0277ea9580c9477053bc040aab5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(158,24-158,53); use=FStar.FiniteSet.Base.fst(158,24-158,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.FiniteSet.Base.set @x2))
      ;; def=FStar.FiniteSet.Base.fst(158,34-158,51); use=FStar.FiniteSet.Base.fst(158,34-158,51)
      (exists ((@x3 Term))
       (! (and
         (HasType @x3 @x2)
         ;; def=FStar.FiniteSet.Base.fst(158,44-158,51); use=FStar.FiniteSet.Base.fst(158,44-158,51)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x2 @x3 @x1)))
        :qid refinement_interpretation_Tm_refine_c98c0277ea9580c9477053bc040aab5f.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x2)))
    :qid refinement_interpretation_Tm_refine_c98c0277ea9580c9477053bc040aab5f))
  :named refinement_interpretation_Tm_refine_c98c0277ea9580c9477053bc040aab5f))
; haseq for Tm_refine_c98c0277ea9580c9477053bc040aab5f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(158,24-158,53); use=FStar.FiniteSet.Base.fst(158,24-158,53)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x0)))
     (Valid (Prims.hasEq U_zero (FStar.FiniteSet.Base.set @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x0))))
    :qid haseqTm_refine_c98c0277ea9580c9477053bc040aab5f))
  :named haseqTm_refine_c98c0277ea9580c9477053bc040aab5f))

(declare-fun Tm_refine_5443b08530bb4b20b0bd02491de7d0de (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(159,8-159,10)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5443b08530bb4b20b0bd02491de7d0de))
  :named refinement_kinding_Tm_refine_5443b08530bb4b20b0bd02491de7d0de))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(159,8-159,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(159,8-159,10)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x2)))
    :qid refinement_interpretation_Tm_refine_5443b08530bb4b20b0bd02491de7d0de))
  :named refinement_interpretation_Tm_refine_5443b08530bb4b20b0bd02491de7d0de))
; haseq for Tm_refine_5443b08530bb4b20b0bd02491de7d0de
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(159,8-159,10)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x0))))
    :qid haseqTm_refine_5443b08530bb4b20b0bd02491de7d0de))
  :named haseqTm_refine_5443b08530bb4b20b0bd02491de7d0de))
; Encoding query formula : forall (a: Prims.eqtype)
;   (s: FStar.FiniteSet.Base.set a {exists (x: a). FStar.FiniteSet.Base.mem x s}).
;   (* - Could not prove post-condition *)
;   forall (any_result:
;     xs:
;     Prims.list a
;       { FStar.FiniteSet.Base.list_nonrepeating xs /\
;         (forall (x: a). FStar.List.Tot.Base.mem x xs = FStar.FiniteSet.Base.mem x s) }).
;     FStar.FiniteSet.Base.set_as_list s == any_result ==>
;     (FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.set_as_list s) /\
;       (forall (x: a).
;           FStar.List.Tot.Base.mem x (FStar.FiniteSet.Base.set_as_list s) =
;           FStar.FiniteSet.Base.mem x s) ==>
;       Cons? (FStar.FiniteSet.Base.set_as_list s)) /\
;     (forall (return_val: _: Prims.list a {Cons? _}).
;         return_val == FStar.FiniteSet.Base.set_as_list s ==>
;         FStar.FiniteSet.Base.set_as_list s == return_val ==>
;         (forall (any_result: a).
;             (FStar.FiniteSet.Base.set_as_list s).hd == any_result ==>
;             FStar.FiniteSet.Base.mem (FStar.FiniteSet.Base.set_as_list s).hd s))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let choose’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x0)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(159,2-159,26)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x0 @x1))
          ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(159,8-159,26)
          (= (FStar.FiniteSet.Base.set_as_list @x0 @x1) @x2))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(159,2-159,26)
         (and
          (implies
           ;; def=FStar.FiniteSet.Base.fsti(63,21-63,79); use=FStar.FiniteSet.Base.fst(159,11-159,26)
           (and
            ;; def=FStar.FiniteSet.Base.fsti(63,21-63,41); use=FStar.FiniteSet.Base.fst(159,11-159,26)
            (BoxBool_proj_0
             (FStar.FiniteSet.Base.list_nonrepeating @x0 (FStar.FiniteSet.Base.set_as_list @x0 @x1)))
            ;; def=FStar.FiniteSet.Base.fsti(63,45-63,79); use=FStar.FiniteSet.Base.fst(159,11-159,26)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 @x0)
               ;; def=FStar.FiniteSet.Base.fsti(63,56-63,78); use=FStar.FiniteSet.Base.fst(159,11-159,26)
               (=
                (FStar.List.Tot.Base.mem @x0 @x3 (FStar.FiniteSet.Base.set_as_list @x0 @x1))
                (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
              :qid @query.2)))
           ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(159,11-159,26)
           (or
            label_1
            ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(159,11-159,26)
            (BoxBool_proj_0
             (Prims.uu___is_Cons U_zero @x0 (FStar.FiniteSet.Base.set_as_list @x0 @x1)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.FiniteSet.Base.fst(159,2-159,26)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x0))
              ;; def=Prims.fst(322,26-322,41); use=FStar.FiniteSet.Base.fst(159,2-159,26)
              (= @x3 (FStar.FiniteSet.Base.set_as_list @x0 @x1))
              ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(159,2-159,26)
              (= (FStar.FiniteSet.Base.set_as_list @x0 @x1) @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(159,2-159,26)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 @x0)
                 ;; def=FStar.FiniteSet.Base.fst(158,61-159,26); use=FStar.FiniteSet.Base.fst(159,2-159,26)
                 (=
                  (Prims.__proj__Cons__item__hd
                   U_zero
                   @x0
                   (FStar.FiniteSet.Base.set_as_list @x0 @x1))
                  @x4))
                ;; def=FStar.FiniteSet.Base.fst(158,67-158,74); use=FStar.FiniteSet.Base.fst(159,2-159,26)
                (or
                 label_2
                 ;; def=FStar.FiniteSet.Base.fst(158,67-158,74); use=FStar.FiniteSet.Base.fst(159,2-159,26)
                 (BoxBool_proj_0
                  (FStar.FiniteSet.Base.mem
                   @x0
                   (Prims.__proj__Cons__item__hd
                    U_zero
                    @x0
                    (FStar.FiniteSet.Base.set_as_list @x0 @x1))
                   @x1))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FiniteSet.Base.choose, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; free var typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype).
;   (* - Could not prove post-condition *)
;   forall (s: FStar.FiniteSet.Base.set a).
;     (* - Could not prove post-condition *)
;     forall (x: a). FStar.FiniteSet.Base.mem x s ==> Prims.hasEq Prims.nat
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let insert_member_cardinality_fact’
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
      (HasType @x0 Prims.eqtype)
      ;; def=FStar.FiniteSet.Base.fsti(233,21-234,56); use=FStar.FiniteSet.Base.fsti(233,21-234,56)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.FiniteSet.Base.set @x0))
         ;; def=FStar.FiniteSet.Base.fsti(233,32-234,56); use=FStar.FiniteSet.Base.fsti(233,32-234,56)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 @x0)
             ;; def=FStar.FiniteSet.Base.fsti(234,4-234,11); use=FStar.FiniteSet.Base.fsti(234,4-234,11)
             (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 @x1)))
            ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fsti(234,16-234,27)
            (or
             label_1
             ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fsti(234,16-234,27)
             (Valid
              ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fsti(234,16-234,27)
              (Prims.hasEq U_zero Prims.nat))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FiniteSet.Base.insert_member_cardinality_fact, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype).
;   (* - Could not prove post-condition *)
;   forall (s: FStar.FiniteSet.Base.set a).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq Prims.nat
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let set_as_list_cardinality_fact’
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
      (HasType @x0 Prims.eqtype)
      ;; def=FStar.FiniteSet.Base.fsti(416,21-417,46); use=FStar.FiniteSet.Base.fsti(416,21-417,46)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.FiniteSet.Base.set @x0))
         ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fsti(417,8-417,14)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fsti(417,8-417,14)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fsti(417,8-417,14)
           (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (FStar.FiniteSet.Base.set_as_list_cardinality_fact, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.empty_set_contains_no_elements_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.emptyset (Term) Term)
(declare-fun FStar.FiniteSet.Base.intro_set (Term Term Term) Term)
(declare-fun Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa (Term) Term)
(declare-fun Tm_abs_35c28690bc18e850364e9a7409b15ae0 () Term)
(declare-fun Tm_abs_dfe8b8c48241b7263d783a66f2a86511 (Term) Term)
; a: eqtype -> Prims.GTot prop
(declare-fun Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f () Term)
(declare-fun Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0 (Term) Term)
; interpretation_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(166,13-166,19); use=FStar.FiniteSet.Base.fsti(166,9-166,20)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
     (and
      ;; def=FStar.FiniteSet.Base.fsti(166,13-166,19); use=FStar.FiniteSet.Base.fsti(166,9-166,20)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f))
; Equation for FStar.FiniteSet.Base.empty_set_contains_no_elements_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
     (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_35c28690bc18e850364e9a7409b15ae0))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
      (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact))
  :named defn_equation_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact))
; Equation for FStar.FiniteSet.Base.empty_set_contains_no_elements_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
      (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(166,2-166,81); use=FStar.FiniteSet.Base.fsti(166,2-166,81)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
        (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x2 (FStar.FiniteSet.Base.emptyset @x1)))))
       :pattern ((FStar.FiniteSet.Base.mem @x1 @x2 (FStar.FiniteSet.Base.emptyset @x1)))
       :qid equation_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
      (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact @u0))
    :qid equation_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact))
  :named equation_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact))
; Equation for FStar.FiniteSet.Base.emptyset
;;; Fact-ids: Name FStar.FiniteSet.Base.emptyset; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(79,4-79,12); use=FStar.FiniteSet.Base.fst(79,4-79,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.FiniteSet.Base.emptyset @x0)
     (FStar.FiniteSet.Base.intro_set
      @x0
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       U_zero
       @x0
       (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
       (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x0))
      (FStar.Ghost.hide U_zero (Prims.list U_zero @x0) (Prims.Nil U_zero @x0))))
    :pattern ((FStar.FiniteSet.Base.emptyset @x0))
    :qid equation_FStar.FiniteSet.Base.emptyset))
  :named equation_FStar.FiniteSet.Base.emptyset))
; Equation for FStar.FiniteSet.Base.intro_set
;;; Fact-ids: Name FStar.FiniteSet.Base.intro_set; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(70,4-70,13); use=FStar.FiniteSet.Base.fst(70,4-70,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.FiniteSet.Base.intro_set @x0 @x1 @x2) @x1)
    :pattern ((FStar.FiniteSet.Base.intro_set @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.intro_set))
  :named equation_FStar.FiniteSet.Base.intro_set))
; haseq for Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0
;;; Fact-ids: Name FStar.FiniteSet.Base.intro_set; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(71,7-71,14); use=FStar.FiniteSet.Base.fst(71,7-71,14)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.FiniteSet.Base.set @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0 @x0))))
    :qid haseqTm_refine_7c3f426ba03699ad4958bfc9f90cefa0))
  :named haseqTm_refine_7c3f426ba03699ad4958bfc9f90cefa0))
; interpretation_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa
;;; Fact-ids: Name FStar.FiniteSet.Base.emptyset; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(79,65-79,70); use=FStar.FiniteSet.Base.fst(79,65-79,70)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x1) @x0) (BoxBool false))
    :pattern ((ApplyTT (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x1) @x0))
    :qid interpretation_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
  :named interpretation_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
; interpretation_Tm_abs_35c28690bc18e850364e9a7409b15ae0
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(166,21-166,81); use=FStar.FiniteSet.Base.fsti(166,21-166,81)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_35c28690bc18e850364e9a7409b15ae0 @x0)
     (Prims.l_Forall U_zero @x0 (Tm_abs_dfe8b8c48241b7263d783a66f2a86511 @x0)))
    :pattern ((ApplyTT Tm_abs_35c28690bc18e850364e9a7409b15ae0 @x0))
    :qid interpretation_Tm_abs_35c28690bc18e850364e9a7409b15ae0))
  :named interpretation_Tm_abs_35c28690bc18e850364e9a7409b15ae0))
; interpretation_Tm_abs_dfe8b8c48241b7263d783a66f2a86511
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(166,21-166,81); use=FStar.FiniteSet.Base.fsti(166,21-166,81)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_dfe8b8c48241b7263d783a66f2a86511 @x1) @x0)
     (Prims.b2t
      (Prims.op_Negation (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.emptyset @x1)))))
    :pattern ((ApplyTT (Tm_abs_dfe8b8c48241b7263d783a66f2a86511 @x1) @x0))
    :qid interpretation_Tm_abs_dfe8b8c48241b7263d783a66f2a86511))
  :named interpretation_Tm_abs_dfe8b8c48241b7263d783a66f2a86511))
; kinding_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_35c28690bc18e850364e9a7409b15ae0))
   ;; def=FStar.FiniteSet.Base.fsti(166,2-166,81); use=FStar.FiniteSet.Base.fsti(166,2-166,81)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
      (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x1 (FStar.FiniteSet.Base.emptyset @x0)))))
     :pattern ((FStar.FiniteSet.Base.mem @x0 @x1 (FStar.FiniteSet.Base.emptyset @x0)))
     :qid l_quant_interp_6755ee1a8a7f8853f743cd33f3a01b55)))
  :named l_quant_interp_6755ee1a8a7f8853f743cd33f3a01b55))
; refinement_interpretation
;;; Fact-ids: Name FStar.FiniteSet.Base.intro_set; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(71,7-71,14); use=FStar.FiniteSet.Base.fst(71,7-71,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0 @x2))
     (HasTypeFuel @u0 @x1 (FStar.FiniteSet.Base.set @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0 @x2)))
    :qid refinement_interpretation_Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0))
  :named refinement_interpretation_Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0))
; refinement kinding
;;; Fact-ids: Name FStar.FiniteSet.Base.intro_set; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(71,7-71,14); use=FStar.FiniteSet.Base.fst(71,7-71,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0))
  :named refinement_kinding_Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.empty_set_contains_no_elements_fact @u0))
    :qid typing_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact))
  :named typing_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.emptyset; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(79,4-79,12); use=FStar.FiniteSet.Base.fst(79,4-79,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.eqtype)
     (HasType (FStar.FiniteSet.Base.emptyset @x0) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.emptyset @x0))
    :qid typing_FStar.FiniteSet.Base.emptyset))
  :named typing_FStar.FiniteSet.Base.emptyset))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intro_set; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(70,4-70,13); use=FStar.FiniteSet.Base.fst(70,4-70,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(72,14-72,33)
      (Valid
       ;; def=FStar.FiniteSet.Base.fst(72,14-72,33); use=FStar.FiniteSet.Base.fst(72,14-72,33)
       (FStar.FiniteSet.Base.has_elements
        @x0
        @x1
        (FStar.Ghost.reveal U_zero (Prims.list U_zero @x0) @x2)))
      (HasType @x0 Prims.eqtype)
      (HasType
       @x1
       (FStar.FunctionalExtensionality.restricted_t
        U_zero
        U_zero
        @x0
        (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)))
      (HasType @x2 (FStar.Ghost.erased U_zero (Prims.list U_zero @x0))))
     (HasType
      (FStar.FiniteSet.Base.intro_set @x0 @x1 @x2)
      (Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0 @x0)))
    :pattern ((FStar.FiniteSet.Base.intro_set @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.intro_set))
  :named typing_FStar.FiniteSet.Base.intro_set))
; typing_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa
;;; Fact-ids: Name FStar.FiniteSet.Base.emptyset; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(79,65-79,70); use=FStar.FiniteSet.Base.fst(79,65-79,70)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x0)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x0))
    :qid typing_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
  :named typing_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
; typing_Tm_abs_35c28690bc18e850364e9a7409b15ae0
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_35c28690bc18e850364e9a7409b15ae0 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_35c28690bc18e850364e9a7409b15ae0))
; typing_Tm_abs_dfe8b8c48241b7263d783a66f2a86511
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(166,21-166,81); use=FStar.FiniteSet.Base.fsti(166,21-166,81)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_dfe8b8c48241b7263d783a66f2a86511 @x0)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_dfe8b8c48241b7263d783a66f2a86511 @x0))
    :qid typing_Tm_abs_dfe8b8c48241b7263d783a66f2a86511))
  :named typing_Tm_abs_dfe8b8c48241b7263d783a66f2a86511))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.empty_set_contains_no_elements_fact ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let empty_set_contains_no_elements_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(167,2-167,4)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(166,8-166,45); use=FStar.FiniteSet.Base.fst(167,2-167,4)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(166,8-166,45); use=FStar.FiniteSet.Base.fst(167,2-167,4)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(166,8-166,45); use=FStar.FiniteSet.Base.fst(167,2-167,4)
                (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(167,2-167,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(167,2-167,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(167,2-167,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(167,2-167,4)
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

; QUERY ID: (FStar.FiniteSet.Base.empty_set_contains_no_elements_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.cardinality (Term Term) Term)
(declare-fun FStar.FiniteSet.Base.cardinality@tok () Term)
(declare-fun FStar.FiniteSet.Base.length_zero_fact (Dummy_sort) Term)
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_abs_0209af1c58be300a103c619a6669bbe8 () Term)
(declare-fun Tm_abs_1f3333750372e9eab192f269abe62a4f (Term Term) Term)
(declare-fun Tm_abs_2eba9615592f895aba899d2c0417a9cf (Term) Term)
; s: set a -> Prims.GTot prop
(declare-fun Tm_arrow_02e66b651ee6f98be8e6f33408e7630d (Term) Term)
; s: set a -> Prims.GTot nat
(declare-fun Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e () Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.length @u0 @x1 @x2)
     (FStar.List.Tot.Base.length.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
; interpretation_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(175,25-175,30); use=FStar.FiniteSet.Base.fsti(175,21-175,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x1))
     (and
      ;; def=FStar.FiniteSet.Base.fsti(175,25-175,30); use=FStar.FiniteSet.Base.fsti(175,21-175,31)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x1)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d))
; interpretation_Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e
;;; Fact-ids: Name FStar.FiniteSet.Base.cardinality; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(69,21-70,12); use=FStar.FiniteSet.Base.fst(67,4-67,15)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e)
     (and
      ;; def=FStar.FiniteSet.Base.fsti(69,21-70,12); use=FStar.FiniteSet.Base.fst(67,4-67,15)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (FStar.FiniteSet.Base.set @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.nat))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e))
    :qid FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e))
  :named FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e))
; Equation for FStar.FiniteSet.Base.length_zero_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
     (FStar.FiniteSet.Base.length_zero_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_0209af1c58be300a103c619a6669bbe8))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
      (FStar.FiniteSet.Base.length_zero_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.length_zero_fact))
  :named defn_equation_FStar.FiniteSet.Base.length_zero_fact))
; Equation for FStar.FiniteSet.Base.length_zero_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
      (FStar.FiniteSet.Base.length_zero_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(175,2-177,52); use=FStar.FiniteSet.Base.fsti(175,2-177,52)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 Prims.eqtype) (HasType @x2 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(176,6-177,52); use=FStar.FiniteSet.Base.fsti(176,6-177,52)
        (and
         ;; def=FStar.FiniteSet.Base.fsti(176,6-176,44); use=FStar.FiniteSet.Base.fsti(176,6-176,44)
         (iff
          ;; def=FStar.FiniteSet.Base.fsti(176,7-176,24); use=FStar.FiniteSet.Base.fsti(176,7-176,24)
          (= (FStar.FiniteSet.Base.cardinality @x1 @x2) (BoxInt 0))
          ;; def=FStar.FiniteSet.Base.fsti(176,30-176,43); use=FStar.FiniteSet.Base.fsti(176,30-176,43)
          (= @x2 (FStar.FiniteSet.Base.emptyset @x1)))
         ;; def=FStar.FiniteSet.Base.fsti(177,7-177,52); use=FStar.FiniteSet.Base.fsti(177,7-177,52)
         (iff
          ;; def=FStar.FiniteSet.Base.fsti(177,8-177,26); use=FStar.FiniteSet.Base.fsti(177,8-177,26)
          (not (= (FStar.FiniteSet.Base.cardinality @x1 @x2) (BoxInt 0)))
          ;; def=FStar.FiniteSet.Base.fsti(177,32-177,51); use=FStar.FiniteSet.Base.fsti(177,32-177,51)
          (exists ((@x3 Term))
           (! (and
             (HasType @x3 @x1)
             ;; def=FStar.FiniteSet.Base.fsti(177,43-177,50); use=FStar.FiniteSet.Base.fsti(177,43-177,50)
             (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x3 @x2)))
            :qid equation_FStar.FiniteSet.Base.length_zero_fact.2)))))
       :pattern ((FStar.FiniteSet.Base.cardinality @x1 @x2))
       :qid equation_FStar.FiniteSet.Base.length_zero_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
      (FStar.FiniteSet.Base.length_zero_fact @u0))
    :qid equation_FStar.FiniteSet.Base.length_zero_fact))
  :named equation_FStar.FiniteSet.Base.length_zero_fact))
; Equation for Prims.l_iff
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.l_iff @x0 @x1) (Prims.l_and (Prims.l_imp @x0 @x1) (Prims.l_imp @x1 @x0)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid equation_Prims.l_iff))
  :named equation_Prims.l_iff))
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.length
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxInt 0)
        (ite
         (is-Prims.Cons @lb4)
         (Prims.op_Addition
          (BoxInt 1)
          (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb4)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
; function token typing
;;; Fact-ids: Name FStar.FiniteSet.Base.cardinality; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,4-67,15); use=FStar.FiniteSet.Base.fst(67,4-67,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType FStar.FiniteSet.Base.cardinality@tok Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e))
     ;; def=FStar.FiniteSet.Base.fst(67,4-67,15); use=FStar.FiniteSet.Base.fst(67,4-67,15)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT FStar.FiniteSet.Base.cardinality@tok @x1) @x2)
        (FStar.FiniteSet.Base.cardinality @x1 @x2))
       :pattern ((FStar.FiniteSet.Base.cardinality @x1 @x2))
       :qid function_token_typing_FStar.FiniteSet.Base.cardinality.1)))
    :pattern ((ApplyTT @x0 FStar.FiniteSet.Base.cardinality@tok))
    :qid function_token_typing_FStar.FiniteSet.Base.cardinality))
  :named function_token_typing_FStar.FiniteSet.Base.cardinality))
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
; interpretation_Tm_abs_0209af1c58be300a103c619a6669bbe8
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(175,21-177,52); use=FStar.FiniteSet.Base.fsti(175,21-177,52)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_0209af1c58be300a103c619a6669bbe8 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_2eba9615592f895aba899d2c0417a9cf @x0)))
    :pattern ((ApplyTT Tm_abs_0209af1c58be300a103c619a6669bbe8 @x0))
    :qid interpretation_Tm_abs_0209af1c58be300a103c619a6669bbe8))
  :named interpretation_Tm_abs_0209af1c58be300a103c619a6669bbe8))
; interpretation_Tm_abs_1f3333750372e9eab192f269abe62a4f
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(177,32-177,51); use=FStar.FiniteSet.Base.fsti(177,32-177,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_1f3333750372e9eab192f269abe62a4f @x1 @x2) @x0)
     (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2)))
    :pattern ((ApplyTT (Tm_abs_1f3333750372e9eab192f269abe62a4f @x1 @x2) @x0))
    :qid interpretation_Tm_abs_1f3333750372e9eab192f269abe62a4f))
  :named interpretation_Tm_abs_1f3333750372e9eab192f269abe62a4f))
; interpretation_Tm_abs_2eba9615592f895aba899d2c0417a9cf
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(175,21-177,52); use=FStar.FiniteSet.Base.fsti(175,21-177,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_2eba9615592f895aba899d2c0417a9cf @x1) @x0)
     (Prims.l_and
      (Prims.l_iff
       (Prims.b2t
        (Prims.op_Equality Prims.int (FStar.FiniteSet.Base.cardinality @x1 @x0) (BoxInt 0)))
       (Prims.eq2 U_zero (FStar.FiniteSet.Base.set @x1) @x0 (FStar.FiniteSet.Base.emptyset @x1)))
      (Prims.l_iff
       (Prims.b2t
        (Prims.op_disEquality Prims.int (FStar.FiniteSet.Base.cardinality @x1 @x0) (BoxInt 0)))
       (Prims.l_Exists U_zero @x1 (Tm_abs_1f3333750372e9eab192f269abe62a4f @x1 @x0)))))
    :pattern ((ApplyTT (Tm_abs_2eba9615592f895aba899d2c0417a9cf @x1) @x0))
    :qid interpretation_Tm_abs_2eba9615592f895aba899d2c0417a9cf))
  :named interpretation_Tm_abs_2eba9615592f895aba899d2c0417a9cf))
; kinding_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(175,25-175,30); use=FStar.FiniteSet.Base.fsti(175,21-175,31)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d))
  :named kinding_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d))
; kinding_Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e
;;; Fact-ids: Name FStar.FiniteSet.Base.cardinality; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e (Tm_type (U_succ U_zero)))
  :named kinding_Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e))
; <==> interpretation
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (iff (Valid @x0) (Valid @x1)) (Valid (Prims.l_iff @x0 @x1)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid l_iff-interp))
  :named l_iff-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(177,32-177,51); use=FStar.FiniteSet.Base.fsti(177,32-177,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.l_Exists U_zero @x0 (Tm_abs_1f3333750372e9eab192f269abe62a4f @x0 @x1)))
     ;; def=FStar.FiniteSet.Base.fsti(177,32-177,51); use=FStar.FiniteSet.Base.fsti(177,32-177,51)
     (exists ((@x2 Term))
      (! (and
        (HasType @x2 @x0)
        ;; def=FStar.FiniteSet.Base.fsti(177,43-177,50); use=FStar.FiniteSet.Base.fsti(177,43-177,50)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 @x1)))
       :qid l_quant_interp_2bbaacda35cb408dbde7bff4ad0d5e9e.1)))
    :pattern ((Valid (Prims.l_Exists U_zero @x0 (Tm_abs_1f3333750372e9eab192f269abe62a4f @x0 @x1))))
    :qid l_quant_interp_2bbaacda35cb408dbde7bff4ad0d5e9e))
  :named l_quant_interp_2bbaacda35cb408dbde7bff4ad0d5e9e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_0209af1c58be300a103c619a6669bbe8))
   ;; def=FStar.FiniteSet.Base.fsti(175,2-177,52); use=FStar.FiniteSet.Base.fsti(175,2-177,52)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(176,6-177,52); use=FStar.FiniteSet.Base.fsti(176,6-177,52)
      (and
       ;; def=FStar.FiniteSet.Base.fsti(176,6-176,44); use=FStar.FiniteSet.Base.fsti(176,6-176,44)
       (iff
        ;; def=FStar.FiniteSet.Base.fsti(176,7-176,24); use=FStar.FiniteSet.Base.fsti(176,7-176,24)
        (= (FStar.FiniteSet.Base.cardinality @x0 @x1) (BoxInt 0))
        ;; def=FStar.FiniteSet.Base.fsti(176,30-176,43); use=FStar.FiniteSet.Base.fsti(176,30-176,43)
        (= @x1 (FStar.FiniteSet.Base.emptyset @x0)))
       ;; def=FStar.FiniteSet.Base.fsti(177,7-177,52); use=FStar.FiniteSet.Base.fsti(177,7-177,52)
       (iff
        ;; def=FStar.FiniteSet.Base.fsti(177,8-177,26); use=FStar.FiniteSet.Base.fsti(177,8-177,26)
        (not (= (FStar.FiniteSet.Base.cardinality @x0 @x1) (BoxInt 0)))
        ;; def=FStar.FiniteSet.Base.fsti(177,32-177,51); use=FStar.FiniteSet.Base.fsti(177,32-177,51)
        (exists ((@x2 Term))
         (! (and
           (HasType @x2 @x0)
           ;; def=FStar.FiniteSet.Base.fsti(177,43-177,50); use=FStar.FiniteSet.Base.fsti(177,43-177,50)
           (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 @x1)))
          :qid l_quant_interp_802a27b2f5e58314c01787e58e1ab67a.1)))))
     :pattern ((FStar.FiniteSet.Base.cardinality @x0 @x1))
     :qid l_quant_interp_802a27b2f5e58314c01787e58e1ab67a)))
  :named l_quant_interp_802a27b2f5e58314c01787e58e1ab67a))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.FiniteSet.Base.cardinality; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,4-67,15); use=FStar.FiniteSet.Base.fst(67,4-67,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT FStar.FiniteSet.Base.cardinality@tok @x0) @x1)
     (FStar.FiniteSet.Base.cardinality @x0 @x1))
    :pattern ((ApplyTT (ApplyTT FStar.FiniteSet.Base.cardinality@tok @x0) @x1))
    :qid token_correspondence_FStar.FiniteSet.Base.cardinality))
  :named token_correspondence_FStar.FiniteSet.Base.cardinality))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (HasType (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.cardinality; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,4-67,15); use=FStar.FiniteSet.Base.fst(67,4-67,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.cardinality @x0 @x1) Prims.nat))
    :pattern ((FStar.FiniteSet.Base.cardinality @x0 @x1))
    :qid typing_FStar.FiniteSet.Base.cardinality))
  :named typing_FStar.FiniteSet.Base.cardinality))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.length_zero_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.length_zero_fact @u0))
    :qid typing_FStar.FiniteSet.Base.length_zero_fact))
  :named typing_FStar.FiniteSet.Base.length_zero_fact))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.length))
  :named typing_FStar.List.Tot.Base.length))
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
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
     (HasType (Prims.l_iff @x0 @x1) Prims.prop))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid typing_Prims.l_iff))
  :named typing_Prims.l_iff))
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
; free var typing
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
; typing_Tm_abs_0209af1c58be300a103c619a6669bbe8
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_0209af1c58be300a103c619a6669bbe8 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_0209af1c58be300a103c619a6669bbe8))
; typing_Tm_abs_1f3333750372e9eab192f269abe62a4f
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(177,32-177,51); use=FStar.FiniteSet.Base.fsti(177,32-177,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_1f3333750372e9eab192f269abe62a4f @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_1f3333750372e9eab192f269abe62a4f @x0 @x1))
    :qid typing_Tm_abs_1f3333750372e9eab192f269abe62a4f))
  :named typing_Tm_abs_1f3333750372e9eab192f269abe62a4f))
; typing_Tm_abs_2eba9615592f895aba899d2c0417a9cf
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(175,21-177,52); use=FStar.FiniteSet.Base.fsti(175,21-177,52)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_2eba9615592f895aba899d2c0417a9cf @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_2eba9615592f895aba899d2c0417a9cf @x0))
    :qid typing_Tm_abs_2eba9615592f895aba899d2c0417a9cf))
  :named typing_Tm_abs_2eba9615592f895aba899d2c0417a9cf))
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




(declare-fun Tm_refine_0723ce415594446863771413fd1a8e22 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(174,36-174,49); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0723ce415594446863771413fd1a8e22 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0723ce415594446863771413fd1a8e22 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0723ce415594446863771413fd1a8e22))
  :named refinement_kinding_Tm_refine_0723ce415594446863771413fd1a8e22))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(174,36-174,49); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0723ce415594446863771413fd1a8e22 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(174,36-174,49); use=FStar.FiniteSet.Base.fst(172,7-181,20)
      (= @x2 (FStar.FiniteSet.Base.emptyset @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0723ce415594446863771413fd1a8e22 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0723ce415594446863771413fd1a8e22))
  :named refinement_interpretation_Tm_refine_0723ce415594446863771413fd1a8e22))
; haseq for Tm_refine_0723ce415594446863771413fd1a8e22
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(174,36-174,49); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0723ce415594446863771413fd1a8e22 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0723ce415594446863771413fd1a8e22 @x0 @x1))))
    :qid haseqTm_refine_0723ce415594446863771413fd1a8e22))
  :named haseqTm_refine_0723ce415594446863771413fd1a8e22))
; _: squash (cardinality s = 0) -> squash (s == emptyset)
(declare-fun Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d (Term Term) Term)
; kinding_Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d))
  :named kinding_Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d @x2 @x3)))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d))
; interpretation_Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d @x1 @x2))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.FiniteSet.Base.fst(172,7-181,20)
      (forall ((@x3 Term))
       (! (implies
         (HasType
          @x3
          (Prims.squash
           (Prims.b2t
            (Prims.op_Equality Prims.int (FStar.FiniteSet.Base.cardinality @x1 @x2) (BoxInt 0)))))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_0723ce415594446863771413fd1a8e22 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d @x1 @x2)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d))
(declare-fun Tm_refine_0f1973c9c3f492b1e843228abe0bc458 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0f1973c9c3f492b1e843228abe0bc458 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0f1973c9c3f492b1e843228abe0bc458 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0f1973c9c3f492b1e843228abe0bc458))
  :named refinement_kinding_Tm_refine_0f1973c9c3f492b1e843228abe0bc458))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0f1973c9c3f492b1e843228abe0bc458 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.FiniteSet.Base.fst(172,7-181,20)
      (implies
       ;; def=FStar.FiniteSet.Base.fst(174,14-174,31); use=FStar.FiniteSet.Base.fst(172,7-181,20)
       (= (FStar.FiniteSet.Base.cardinality @x2 @x3) (BoxInt 0))
       ;; def=FStar.FiniteSet.Base.fst(174,36-174,49); use=FStar.FiniteSet.Base.fst(172,7-181,20)
       (= @x3 (FStar.FiniteSet.Base.emptyset @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0f1973c9c3f492b1e843228abe0bc458 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0f1973c9c3f492b1e843228abe0bc458))
  :named refinement_interpretation_Tm_refine_0f1973c9c3f492b1e843228abe0bc458))
; haseq for Tm_refine_0f1973c9c3f492b1e843228abe0bc458
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0f1973c9c3f492b1e843228abe0bc458 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0f1973c9c3f492b1e843228abe0bc458 @x0 @x1))))
    :qid haseqTm_refine_0f1973c9c3f492b1e843228abe0bc458))
  :named haseqTm_refine_0f1973c9c3f492b1e843228abe0bc458))



; _: squash (s == emptyset) -> squash (cardinality s = 0)
(declare-fun Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63 (Term Term) Term)
; kinding_Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63))
  :named kinding_Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63 @x2 @x3)))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63))
; interpretation_Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63 @x1 @x2))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.FiniteSet.Base.fst(172,7-181,20)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_0723ce415594446863771413fd1a8e22 @x1 @x2))
         (HasType
          (ApplyTT @x0 @x3)
          (Prims.squash
           (Prims.b2t
            (Prims.op_Equality Prims.int (FStar.FiniteSet.Base.cardinality @x2 @x1) (BoxInt 0))))))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63 @x1 @x2)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63))
(declare-fun Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7))
  :named refinement_kinding_Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.FiniteSet.Base.fst(172,7-181,20)
      (implies
       ;; def=FStar.FiniteSet.Base.fst(176,14-176,27); use=FStar.FiniteSet.Base.fst(172,7-181,20)
       (= @x2 (FStar.FiniteSet.Base.emptyset @x3))
       ;; def=FStar.FiniteSet.Base.fst(176,32-176,49); use=FStar.FiniteSet.Base.fst(172,7-181,20)
       (= (FStar.FiniteSet.Base.cardinality @x3 @x2) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7))
  :named refinement_interpretation_Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7))
; haseq for Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7 @x0 @x1))))
    :qid haseqTm_refine_ba7e45a945b202dd4ce2ccf361a940b7))
  :named haseqTm_refine_ba7e45a945b202dd4ce2ccf361a940b7))


(declare-fun Tm_refine_5443b08530bb4b20b0bd02491de7d0de (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(180,24-180,26)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5443b08530bb4b20b0bd02491de7d0de))
  :named refinement_kinding_Tm_refine_5443b08530bb4b20b0bd02491de7d0de))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(180,24-180,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(180,24-180,26)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x2)))
    :qid refinement_interpretation_Tm_refine_5443b08530bb4b20b0bd02491de7d0de))
  :named refinement_interpretation_Tm_refine_5443b08530bb4b20b0bd02491de7d0de))
; haseq for Tm_refine_5443b08530bb4b20b0bd02491de7d0de
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(180,24-180,26)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x0))))
    :qid haseqTm_refine_5443b08530bb4b20b0bd02491de7d0de))
  :named haseqTm_refine_5443b08530bb4b20b0bd02491de7d0de))
(declare-fun Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(117,16-117,31); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac))
  :named refinement_kinding_Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(117,16-117,31); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(117,16-117,31); use=FStar.FiniteSet.Base.fst(172,7-181,20)
      (exists ((@x4 Term))
       (! (and
         (HasType @x4 @x2)
         ;; def=FStar.FiniteSet.Base.fst(179,32-179,39); use=FStar.FiniteSet.Base.fst(172,7-181,20)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x2 @x4 @x3)))
        :qid refinement_interpretation_Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac))
  :named refinement_interpretation_Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac))
; haseq for Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(117,16-117,31); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac @x0 @x1))))
    :qid haseqTm_refine_8cc4fd521d5a7f32abe7141496cc32ac))
  :named haseqTm_refine_8cc4fd521d5a7f32abe7141496cc32ac))
; _: squash (cardinality s <> 0) -> squash (exists (x: a). mem x s)
(declare-fun Tm_arrow_9020c7291d0535898e47db892c186616 (Term Term) Term)
; kinding_Tm_arrow_9020c7291d0535898e47db892c186616
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_9020c7291d0535898e47db892c186616 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_9020c7291d0535898e47db892c186616 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_9020c7291d0535898e47db892c186616))
  :named kinding_Tm_arrow_9020c7291d0535898e47db892c186616))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9020c7291d0535898e47db892c186616 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9020c7291d0535898e47db892c186616 @x2 @x3)))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_9020c7291d0535898e47db892c186616))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_9020c7291d0535898e47db892c186616))
; interpretation_Tm_arrow_9020c7291d0535898e47db892c186616
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9020c7291d0535898e47db892c186616 @x1 @x2))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.FiniteSet.Base.fst(172,7-181,20)
      (forall ((@x3 Term))
       (! (implies
         (HasType
          @x3
          (Prims.squash
           (Prims.b2t
            (Prims.op_disEquality Prims.int (FStar.FiniteSet.Base.cardinality @x1 @x2) (BoxInt 0)))))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_8cc4fd521d5a7f32abe7141496cc32ac @x1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_9020c7291d0535898e47db892c186616.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9020c7291d0535898e47db892c186616 @x1 @x2)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_9020c7291d0535898e47db892c186616))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_9020c7291d0535898e47db892c186616))
(declare-fun Tm_refine_33fee3d023f00628068bd8c09a15943e (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_33fee3d023f00628068bd8c09a15943e @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_33fee3d023f00628068bd8c09a15943e @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_33fee3d023f00628068bd8c09a15943e))
  :named refinement_kinding_Tm_refine_33fee3d023f00628068bd8c09a15943e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_33fee3d023f00628068bd8c09a15943e @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.FiniteSet.Base.fst(172,7-181,20)
      (implies
       ;; def=FStar.FiniteSet.Base.fst(178,14-178,32); use=FStar.FiniteSet.Base.fst(172,7-181,20)
       (not (= (FStar.FiniteSet.Base.cardinality @x2 @x3) (BoxInt 0)))
       ;; def=FStar.Classical.Sugar.fsti(117,16-117,31); use=FStar.FiniteSet.Base.fst(172,7-181,20)
       (exists ((@x4 Term))
        (! (and
          (HasType @x4 @x2)
          ;; def=FStar.FiniteSet.Base.fst(179,32-179,39); use=FStar.FiniteSet.Base.fst(172,7-181,20)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x2 @x4 @x3)))
         :qid refinement_interpretation_Tm_refine_33fee3d023f00628068bd8c09a15943e.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_33fee3d023f00628068bd8c09a15943e @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_33fee3d023f00628068bd8c09a15943e))
  :named refinement_interpretation_Tm_refine_33fee3d023f00628068bd8c09a15943e))
; haseq for Tm_refine_33fee3d023f00628068bd8c09a15943e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.FiniteSet.Base.fst(172,7-181,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_33fee3d023f00628068bd8c09a15943e @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_33fee3d023f00628068bd8c09a15943e @x0 @x1))))
    :qid haseqTm_refine_33fee3d023f00628068bd8c09a15943e))
  :named haseqTm_refine_33fee3d023f00628068bd8c09a15943e))
; s: set a -> Prims.GTot nat
(declare-fun Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 (Term) Term)
; kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@x0 Term))
   (! (HasType (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x2)))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named FStar.FiniteSet.Base_pre_typing_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
; interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x1))
     ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
     (forall ((@x2 Term))
      (! (implies (HasType @x2 (FStar.FiniteSet.Base.set @x1)) (HasType (ApplyTT @x0 @x2) Prims.nat))
       :pattern ((ApplyTT @x0 @x2))
       :qid FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x1)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
(declare-fun Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 (Term) Term)
; typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(68,2-68,28); use=FStar.FiniteSet.Base.fst(68,2-68,28)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x0)
     (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0))
    :pattern ((Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x0))
    :qid typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
  :named typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
; interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(68,2-68,28); use=FStar.FiniteSet.Base.fst(68,2-68,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x1) @x0)
     (FStar.List.Tot.Base.length U_zero @x1 (FStar.FiniteSet.Base.set_as_list @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x1) @x0))
    :qid interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
  :named interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.FiniteSet.Base.cardinality@tok))
  :named @kick_partial_app_583621cd1cf3ee83dc07a560ed54e3d3))
(declare-fun Tm_refine_a25047a63555aa8526acfc6b452ea334 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(171,2-181,20); use=FStar.FiniteSet.Base.fst(171,2-181,20)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a25047a63555aa8526acfc6b452ea334 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a25047a63555aa8526acfc6b452ea334 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a25047a63555aa8526acfc6b452ea334))
  :named refinement_kinding_Tm_refine_a25047a63555aa8526acfc6b452ea334))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(171,2-181,20); use=FStar.FiniteSet.Base.fst(171,2-181,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a25047a63555aa8526acfc6b452ea334 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(171,2-181,20); use=FStar.FiniteSet.Base.fst(171,2-181,20)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.FiniteSet.Base.set @x2))
         ;; def=FStar.FiniteSet.Base.fst(171,43-171,130); use=FStar.FiniteSet.Base.fst(171,2-181,20)
         (and
          ;; def=FStar.FiniteSet.Base.fst(171,43-171,81); use=FStar.FiniteSet.Base.fst(171,2-181,20)
          (iff
           ;; def=FStar.FiniteSet.Base.fst(171,44-171,61); use=FStar.FiniteSet.Base.fst(171,2-181,20)
           (= (FStar.FiniteSet.Base.cardinality @x2 @x3) (BoxInt 0))
           ;; def=FStar.FiniteSet.Base.fst(171,67-171,80); use=FStar.FiniteSet.Base.fst(171,2-181,20)
           (= @x3 (FStar.FiniteSet.Base.emptyset @x2)))
          ;; def=FStar.FiniteSet.Base.fst(171,85-171,130); use=FStar.FiniteSet.Base.fst(171,2-181,20)
          (iff
           ;; def=FStar.FiniteSet.Base.fst(171,86-171,104); use=FStar.FiniteSet.Base.fst(171,2-181,20)
           (not (= (FStar.FiniteSet.Base.cardinality @x2 @x3) (BoxInt 0)))
           ;; def=FStar.FiniteSet.Base.fst(171,110-171,129); use=FStar.FiniteSet.Base.fst(171,2-181,20)
           (exists ((@x4 Term))
            (! (and
              (HasType @x4 @x2)
              ;; def=FStar.FiniteSet.Base.fst(171,121-171,128); use=FStar.FiniteSet.Base.fst(171,2-181,20)
              (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x2 @x4 @x3)))
             :qid refinement_interpretation_Tm_refine_a25047a63555aa8526acfc6b452ea334.2)))))
        :qid refinement_interpretation_Tm_refine_a25047a63555aa8526acfc6b452ea334.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a25047a63555aa8526acfc6b452ea334 @x2)))
    :qid refinement_interpretation_Tm_refine_a25047a63555aa8526acfc6b452ea334))
  :named refinement_interpretation_Tm_refine_a25047a63555aa8526acfc6b452ea334))
; haseq for Tm_refine_a25047a63555aa8526acfc6b452ea334
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(171,2-181,20); use=FStar.FiniteSet.Base.fst(171,2-181,20)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a25047a63555aa8526acfc6b452ea334 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a25047a63555aa8526acfc6b452ea334 @x0))))
    :qid haseqTm_refine_a25047a63555aa8526acfc6b452ea334))
  :named haseqTm_refine_a25047a63555aa8526acfc6b452ea334))
; x: eqtype   -> squash (forall (s: set x).           (cardinality s = 0 <==> s == emptyset) /\           (cardinality s <> 0 <==> (exists (x: x). mem x s)))
(declare-fun Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6 () Term)
; kinding_Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(171,23-171,29); use=FStar.FiniteSet.Base.fst(171,2-181,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6))
; interpretation_Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(171,23-171,29); use=FStar.FiniteSet.Base.fst(171,2-181,20)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6)
     (and
      ;; def=FStar.FiniteSet.Base.fst(171,23-171,29); use=FStar.FiniteSet.Base.fst(171,2-181,20)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_a25047a63555aa8526acfc6b452ea334 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6))
(declare-fun Tm_refine_2c878959a795bc9dfd85933a471e4b9c () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_2c878959a795bc9dfd85933a471e4b9c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_2c878959a795bc9dfd85933a471e4b9c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(171,2-181,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_2c878959a795bc9dfd85933a471e4b9c)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(171,2-181,20)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.eqtype)
         ;; def=FStar.FiniteSet.Base.fst(171,2-181,20); use=FStar.FiniteSet.Base.fst(171,2-181,20)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 (FStar.FiniteSet.Base.set @x2))
            ;; def=FStar.FiniteSet.Base.fst(171,43-171,130); use=FStar.FiniteSet.Base.fst(171,2-181,20)
            (and
             ;; def=FStar.FiniteSet.Base.fst(171,43-171,81); use=FStar.FiniteSet.Base.fst(171,2-181,20)
             (iff
              ;; def=FStar.FiniteSet.Base.fst(171,44-171,61); use=FStar.FiniteSet.Base.fst(171,2-181,20)
              (= (FStar.FiniteSet.Base.cardinality @x2 @x3) (BoxInt 0))
              ;; def=FStar.FiniteSet.Base.fst(171,67-171,80); use=FStar.FiniteSet.Base.fst(171,2-181,20)
              (= @x3 (FStar.FiniteSet.Base.emptyset @x2)))
             ;; def=FStar.FiniteSet.Base.fst(171,85-171,130); use=FStar.FiniteSet.Base.fst(171,2-181,20)
             (iff
              ;; def=FStar.FiniteSet.Base.fst(171,86-171,104); use=FStar.FiniteSet.Base.fst(171,2-181,20)
              (not (= (FStar.FiniteSet.Base.cardinality @x2 @x3) (BoxInt 0)))
              ;; def=FStar.FiniteSet.Base.fst(171,110-171,129); use=FStar.FiniteSet.Base.fst(171,2-181,20)
              (exists ((@x4 Term))
               (! (and
                 (HasType @x4 @x2)
                 ;; def=FStar.FiniteSet.Base.fst(171,121-171,128); use=FStar.FiniteSet.Base.fst(171,2-181,20)
                 (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x2 @x4 @x3)))
                :qid refinement_interpretation_Tm_refine_2c878959a795bc9dfd85933a471e4b9c.3)))))
           :qid refinement_interpretation_Tm_refine_2c878959a795bc9dfd85933a471e4b9c.2)))
        :qid refinement_interpretation_Tm_refine_2c878959a795bc9dfd85933a471e4b9c.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_2c878959a795bc9dfd85933a471e4b9c))
    :qid refinement_interpretation_Tm_refine_2c878959a795bc9dfd85933a471e4b9c))
  :named refinement_interpretation_Tm_refine_2c878959a795bc9dfd85933a471e4b9c))
; haseq for Tm_refine_2c878959a795bc9dfd85933a471e4b9c
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_2c878959a795bc9dfd85933a471e4b9c))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_2c878959a795bc9dfd85933a471e4b9c))

; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.FiniteSet.Base.length_zero_fact ==> p pure_result) ==>
;     (forall (a: Prims.eqtype).
;         (* - Could not prove post-condition *)
;         forall (s: FStar.FiniteSet.Base.set a).
;           (* - Could not prove post-condition *)
;           forall (pure_result: Prims.unit).
;             (fun s ->
;                 FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list s)
;                 <:
;                 Prims.GTot Prims.nat) ==
;             FStar.FiniteSet.Base.cardinality ==>
;             (forall (_: Prims.squash (FStar.FiniteSet.Base.cardinality s = 0)).
;                 (* - Could not prove post-condition *)
;                 FStar.FunctionalExtensionality.feq s FStar.FiniteSet.Base.emptyset /\
;                 (forall (pure_result: Prims.unit).
;                     FStar.FunctionalExtensionality.feq s FStar.FiniteSet.Base.emptyset ==>
;                     s == FStar.FiniteSet.Base.emptyset)) /\
;             (forall (any_result:
;                 (_: Prims.squash (FStar.FiniteSet.Base.cardinality s = 0)
;                     -> Prims.squash (s == FStar.FiniteSet.Base.emptyset)))
;                 (any_result:
;                 Prims.squash (FStar.FiniteSet.Base.cardinality s = 0 ==>
;                     s == FStar.FiniteSet.Base.emptyset))
;                 (any_result:
;                 Prims.squash (FStar.FiniteSet.Base.cardinality s = 0 ==>
;                     s == FStar.FiniteSet.Base.emptyset)).
;                 (forall (_: Prims.squash (s == FStar.FiniteSet.Base.emptyset)).
;                     (* - Could not prove post-condition *)
;                     FStar.FiniteSet.Base.set_as_list s == [] /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.FiniteSet.Base.set_as_list s == [] ==>
;                         FStar.FiniteSet.Base.cardinality s = 0)) /\
;                 (forall (any_result:
;                     (_: Prims.squash (s == FStar.FiniteSet.Base.emptyset)
;                         -> Prims.squash (FStar.FiniteSet.Base.cardinality s = 0)))
;                     (any_result:
;                     Prims.squash (s == FStar.FiniteSet.Base.emptyset ==>
;                         FStar.FiniteSet.Base.cardinality s = 0))
;                     (any_result:
;                     Prims.squash (s == FStar.FiniteSet.Base.emptyset ==>
;                         FStar.FiniteSet.Base.cardinality s = 0)).
;                     (forall (_: Prims.squash (FStar.FiniteSet.Base.cardinality s <> 0)).
;                         (* - Could not prove post-condition *)
;                         forall (any_result:
;                           xs:
;                           Prims.list a
;                             { FStar.FiniteSet.Base.list_nonrepeating xs /\
;                               (forall (x: a).
;                                   FStar.List.Tot.Base.mem x xs = FStar.FiniteSet.Base.mem x s) }).
;                           FStar.FiniteSet.Base.set_as_list s == any_result ==>
;                           (FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.set_as_list s
;                                 ) /\
;                             (forall (x: a).
;                                 FStar.List.Tot.Base.mem x (FStar.FiniteSet.Base.set_as_list s) =
;                                 FStar.FiniteSet.Base.mem x s) ==>
;                             Cons? (FStar.FiniteSet.Base.set_as_list s)) /\
;                           (forall (return_val: _: Prims.list a {Cons? _}).
;                               return_val == FStar.FiniteSet.Base.set_as_list s ==>
;                               FStar.FiniteSet.Base.set_as_list s == return_val ==>
;                               (forall (any_result: a).
;                                   (FStar.FiniteSet.Base.set_as_list s).hd == any_result ==>
;                                   (forall (_: Prims.unit).
;                                       (* - Could not prove post-condition *)
;                                       FStar.FiniteSet.Base.mem (FStar.FiniteSet.Base.set_as_list s)
;                                           .hd
;                                         s)))) /\
;                     (forall (any_result:
;                         (_: Prims.squash (FStar.FiniteSet.Base.cardinality s <> 0)
;                             -> Prims.squash (exists (x: a). FStar.FiniteSet.Base.mem x s)))
;                         (any_result:
;                         Prims.squash (FStar.FiniteSet.Base.cardinality s <> 0 ==>
;                             (exists (x: a). FStar.FiniteSet.Base.mem x s))).
;                         (FStar.FiniteSet.Base.cardinality s <> 0 ==>
;                           (exists (x: a). FStar.FiniteSet.Base.mem x s)) ==>
;                         (FStar.FiniteSet.Base.cardinality s = 0 <==>
;                           s == FStar.FiniteSet.Base.emptyset) /\
;                         (FStar.FiniteSet.Base.cardinality s <> 0 <==>
;                           (exists (x: a). FStar.FiniteSet.Base.mem x s)))))) /\
;     (forall (any_result:
;         (x: Prims.eqtype
;             -> Prims.squash (forall (s: FStar.FiniteSet.Base.set x).
;                     (FStar.FiniteSet.Base.cardinality s = 0 <==> s == FStar.FiniteSet.Base.emptyset) /\
;                     (FStar.FiniteSet.Base.cardinality s <> 0 <==>
;                       (exists (x: x). FStar.FiniteSet.Base.mem x s)))))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype) (s: FStar.FiniteSet.Base.set x).
;               (FStar.FiniteSet.Base.cardinality s = 0 <==> s == FStar.FiniteSet.Base.emptyset) /\
;               (FStar.FiniteSet.Base.cardinality s <> 0 <==>
;                 (exists (x: x). FStar.FiniteSet.Base.mem x s))))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype) (s: FStar.FiniteSet.Base.set x).
;               (FStar.FiniteSet.Base.cardinality s = 0 <==> s == FStar.FiniteSet.Base.emptyset) /\
;               (FStar.FiniteSet.Base.cardinality s <> 0 <==>
;                 (exists (x: x). FStar.FiniteSet.Base.mem x s)))).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let length_zero_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(171,2-181,20)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(170,8-170,26); use=FStar.FiniteSet.Base.fst(171,2-181,20)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(170,8-170,26); use=FStar.FiniteSet.Base.fst(171,2-181,20)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(170,8-170,26); use=FStar.FiniteSet.Base.fst(171,2-181,20)
                (FStar.FiniteSet.Base.length_zero_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(171,2-181,20)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(171,2-181,20)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(171,2-181,20)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(171,2-181,20)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(171,2-181,20)
         (and
          ;; def=FStar.FiniteSet.Base.fst(171,2-181,20); use=FStar.FiniteSet.Base.fst(171,2-181,20)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.eqtype)
             ;; def=FStar.FiniteSet.Base.fst(171,2-181,20); use=FStar.FiniteSet.Base.fst(171,2-181,20)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (FStar.FiniteSet.Base.set @x2))
                ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(173,4-173,17)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.unit)
                    ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.FiniteSet.Base.fst(173,4-173,17)
                    (=
                     (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x2)
                     (ApplyTT FStar.FiniteSet.Base.cardinality@tok @x2)))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                   (and
                    ;; def=FStar.FiniteSet.Base.fst(172,7-181,20); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                    (forall ((@x5 Term))
                     (! (implies
                       (HasType
                        @x5
                        (Prims.squash
                         (Prims.b2t
                          (Prims.op_Equality
                           Prims.int
                           (FStar.FiniteSet.Base.cardinality @x2 @x3)
                           (BoxInt 0)))))
                       ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(175,12-175,18)
                       (and
                        ;; def=FStar.FiniteSet.Base.fst(175,19-175,35); use=FStar.FiniteSet.Base.fst(175,12-175,18)
                        (or
                         label_3
                         ;; def=FStar.FiniteSet.Base.fst(175,19-175,35); use=FStar.FiniteSet.Base.fst(175,12-175,18)
                         (Valid
                          ;; def=FStar.FiniteSet.Base.fst(175,19-175,35); use=FStar.FiniteSet.Base.fst(175,12-175,18)
                          (FStar.FunctionalExtensionality.feq
                           U_zero
                           U_zero
                           @x2
                           (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                           @x3
                           (FStar.FiniteSet.Base.emptyset @x2))))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(175,12-175,18)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.unit)
                            ;; def=FStar.FiniteSet.Base.fst(175,19-175,35); use=FStar.FiniteSet.Base.fst(175,12-175,18)
                            (Valid
                             ;; def=FStar.FiniteSet.Base.fst(175,19-175,35); use=FStar.FiniteSet.Base.fst(175,12-175,18)
                             (FStar.FunctionalExtensionality.feq
                              U_zero
                              U_zero
                              @x2
                              (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                              @x3
                              (FStar.FiniteSet.Base.emptyset @x2))))
                           ;; def=FStar.FiniteSet.Base.fst(174,36-174,49); use=FStar.FiniteSet.Base.fst(175,12-175,35)
                           (or
                            label_4
                            ;; def=FStar.FiniteSet.Base.fst(174,36-174,49); use=FStar.FiniteSet.Base.fst(175,12-175,35)
                            (= @x3 (FStar.FiniteSet.Base.emptyset @x2))))
                          :qid @query.7))))
                      :qid @query.6))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                    (forall ((@x5 Term))
                     (! (implies
                       (HasType @x5 (Tm_arrow_aa77fcf2973c6c1fa7dbb0ee1538669d @x2 @x3))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                       (forall ((@x6 Term))
                        (! (implies
                          (HasType @x6 (Tm_refine_0f1973c9c3f492b1e843228abe0bc458 @x2 @x3))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                          (forall ((@x7 Term))
                           (! (implies
                             (HasType @x7 (Tm_refine_0f1973c9c3f492b1e843228abe0bc458 @x2 @x3))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                             (and
                              ;; def=FStar.FiniteSet.Base.fst(172,7-181,20); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                              (forall ((@x8 Term))
                               (! (implies
                                 (HasType @x8 (Tm_refine_0723ce415594446863771413fd1a8e22 @x3 @x2))
                                 ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(177,12-177,18)
                                 (and
                                  ;; def=FStar.FiniteSet.Base.fst(177,19-177,40); use=FStar.FiniteSet.Base.fst(177,12-177,18)
                                  (or
                                   label_5
                                   ;; def=FStar.FiniteSet.Base.fst(177,19-177,40); use=FStar.FiniteSet.Base.fst(177,12-177,18)
                                   (=
                                    (FStar.FiniteSet.Base.set_as_list @x2 @x3)
                                    (Prims.Nil U_zero @x2)))
                                  ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(177,12-177,18)
                                  (forall ((@x9 Term))
                                   (! (implies
                                     (and
                                      (HasType @x9 Prims.unit)
                                      ;; def=FStar.FiniteSet.Base.fst(177,19-177,40); use=FStar.FiniteSet.Base.fst(177,12-177,18)
                                      (=
                                       (FStar.FiniteSet.Base.set_as_list @x2 @x3)
                                       (Prims.Nil U_zero @x2)))
                                     ;; def=FStar.FiniteSet.Base.fst(176,32-176,49); use=FStar.FiniteSet.Base.fst(177,12-177,40)
                                     (or
                                      label_6
                                      ;; def=FStar.FiniteSet.Base.fst(176,32-176,49); use=FStar.FiniteSet.Base.fst(177,12-177,40)
                                      (= (FStar.FiniteSet.Base.cardinality @x2 @x3) (BoxInt 0))))
                                    :qid @query.12))))
                                :qid @query.11))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                              (forall ((@x8 Term))
                               (! (implies
                                 (HasType @x8 (Tm_arrow_fc1ab91416a47ca5f8cdf3f5f64b0f63 @x3 @x2))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                                 (forall ((@x9 Term))
                                  (! (implies
                                    (HasType
                                     @x9
                                     (Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7 @x3 @x2))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                                    (forall ((@x10 Term))
                                     (! (implies
                                       (HasType
                                        @x10
                                        (Tm_refine_ba7e45a945b202dd4ce2ccf361a940b7 @x3 @x2))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                                       (and
                                        ;; def=FStar.FiniteSet.Base.fst(172,7-181,20); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                                        (forall ((@x11 Term))
                                         (! (implies
                                           (HasType
                                            @x11
                                            (Prims.squash
                                             (Prims.b2t
                                              (Prims.op_disEquality
                                               Prims.int
                                               (FStar.FiniteSet.Base.cardinality @x2 @x3)
                                               (BoxInt 0)))))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(179,12-181,19)
                                           (forall ((@x12 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x12
                                                (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x2 @x3))
                                               ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(180,24-180,42)
                                               (= (FStar.FiniteSet.Base.set_as_list @x2 @x3) @x12))
                                              ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(179,12-181,19)
                                              (and
                                               (implies
                                                ;; def=FStar.FiniteSet.Base.fsti(63,21-63,79); use=FStar.FiniteSet.Base.fst(180,27-180,42)
                                                (and
                                                 ;; def=FStar.FiniteSet.Base.fsti(63,21-63,41); use=FStar.FiniteSet.Base.fst(180,27-180,42)
                                                 (BoxBool_proj_0
                                                  (FStar.FiniteSet.Base.list_nonrepeating
                                                   @x2
                                                   (FStar.FiniteSet.Base.set_as_list @x2 @x3)))
                                                 ;; def=FStar.FiniteSet.Base.fsti(63,45-63,79); use=FStar.FiniteSet.Base.fst(180,27-180,42)
                                                 (forall ((@x13 Term))
                                                  (! (implies
                                                    (HasType @x13 @x2)
                                                    ;; def=FStar.FiniteSet.Base.fsti(63,56-63,78); use=FStar.FiniteSet.Base.fst(180,27-180,42)
                                                    (=
                                                     (FStar.List.Tot.Base.mem
                                                      @x2
                                                      @x13
                                                      (FStar.FiniteSet.Base.set_as_list @x2 @x3))
                                                     (FStar.FiniteSet.Base.mem @x2 @x13 @x3)))
                                                   :qid @query.18)))
                                                ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(180,27-180,42)
                                                (or
                                                 label_7
                                                 ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(180,27-180,42)
                                                 (BoxBool_proj_0
                                                  (Prims.uu___is_Cons
                                                   U_zero
                                                   @x2
                                                   (FStar.FiniteSet.Base.set_as_list @x2 @x3)))))
                                               ;; def=Prims.fst(322,2-322,58); use=FStar.FiniteSet.Base.fst(179,12-181,19)
                                               (forall ((@x13 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x13
                                                    (Tm_refine_5443b08530bb4b20b0bd02491de7d0de @x2))
                                                   ;; def=Prims.fst(322,26-322,41); use=FStar.FiniteSet.Base.fst(179,12-181,19)
                                                   (=
                                                    @x13
                                                    (FStar.FiniteSet.Base.set_as_list @x2 @x3))
                                                   ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(179,12-181,19)
                                                   (=
                                                    (FStar.FiniteSet.Base.set_as_list @x2 @x3)
                                                    @x13))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(179,12-181,19)
                                                  (forall ((@x14 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x14 @x2)
                                                      ;; def=FStar.Classical.Sugar.fsti(115,9-115,10); use=FStar.FiniteSet.Base.fst(179,12-181,19)
                                                      (=
                                                       (Prims.__proj__Cons__item__hd
                                                        U_zero
                                                        @x2
                                                        (FStar.FiniteSet.Base.set_as_list @x2 @x3))
                                                       @x14))
                                                     ;; def=FStar.FiniteSet.Base.fst(179,12-181,19); use=FStar.FiniteSet.Base.fst(179,12-181,19)
                                                     (forall ((@x15 Term))
                                                      (! (implies
                                                        (HasType @x15 Prims.unit)
                                                        ;; def=FStar.FiniteSet.Base.fst(179,32-179,39); use=FStar.FiniteSet.Base.fst(181,17-181,19)
                                                        (or
                                                         label_8
                                                         ;; def=FStar.FiniteSet.Base.fst(179,32-179,39); use=FStar.FiniteSet.Base.fst(181,17-181,19)
                                                         (BoxBool_proj_0
                                                          (FStar.FiniteSet.Base.mem
                                                           @x2
                                                           (Prims.__proj__Cons__item__hd
                                                            U_zero
                                                            @x2
                                                            (FStar.FiniteSet.Base.set_as_list
                                                             @x2
                                                             @x3))
                                                           @x3))))
                                                       :qid @query.21)))
                                                    :qid @query.20)))
                                                 :qid @query.19))))
                                             :qid @query.17)))
                                          :qid @query.16))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                                        (forall ((@x11 Term))
                                         (! (implies
                                           (HasType
                                            @x11
                                            (Tm_arrow_9020c7291d0535898e47db892c186616 @x2 @x3))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(172,7-181,20)
                                           (forall ((@x12 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x12
                                                (Tm_refine_33fee3d023f00628068bd8c09a15943e @x2 @x3))
                                               ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                               (implies
                                                ;; def=FStar.FiniteSet.Base.fst(178,14-178,32); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                                (not
                                                 (=
                                                  (FStar.FiniteSet.Base.cardinality @x2 @x3)
                                                  (BoxInt 0)))
                                                ;; def=FStar.Classical.Sugar.fsti(117,16-117,31); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                                (exists ((@x13 Term))
                                                 (! (and
                                                   (HasType @x13 @x2)
                                                   ;; def=FStar.FiniteSet.Base.fst(179,32-179,39); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                                   (BoxBool_proj_0
                                                    (FStar.FiniteSet.Base.mem @x2 @x13 @x3)))
                                                  :qid @query.24))))
                                              ;; def=FStar.FiniteSet.Base.fst(171,43-171,130); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                              (and
                                               ;; def=FStar.FiniteSet.Base.fst(171,43-171,81); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                               (or
                                                label_9
                                                ;; def=FStar.FiniteSet.Base.fst(171,43-171,81); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                                (iff
                                                 ;; def=FStar.FiniteSet.Base.fst(171,44-171,61); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                                 (=
                                                  (FStar.FiniteSet.Base.cardinality @x2 @x3)
                                                  (BoxInt 0))
                                                 ;; def=FStar.FiniteSet.Base.fst(171,67-171,80); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                                 (= @x3 (FStar.FiniteSet.Base.emptyset @x2))))
                                               ;; def=FStar.FiniteSet.Base.fst(171,85-171,130); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                               (or
                                                label_10
                                                ;; def=FStar.FiniteSet.Base.fst(171,85-171,130); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                                (iff
                                                 ;; def=FStar.FiniteSet.Base.fst(171,86-171,104); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                                 (not
                                                  (=
                                                   (FStar.FiniteSet.Base.cardinality @x2 @x3)
                                                   (BoxInt 0)))
                                                 ;; def=FStar.FiniteSet.Base.fst(171,110-171,129); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                                 (exists ((@x13 Term))
                                                  (! (and
                                                    (HasType @x13 @x2)
                                                    ;; def=FStar.FiniteSet.Base.fst(171,121-171,128); use=FStar.FiniteSet.Base.fst(178,4-181,19)
                                                    (BoxBool_proj_0
                                                     (FStar.FiniteSet.Base.mem @x2 @x13 @x3)))
                                                   :qid @query.25))))))
                                             :qid @query.23)))
                                          :qid @query.22))))
                                      :qid @query.15)))
                                   :qid @query.14)))
                                :qid @query.13))))
                            :qid @query.10)))
                         :qid @query.9)))
                      :qid @query.8))))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(171,2-181,20)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Tm_arrow_b280ef503a11bb8fe3ef2024adb7ecd6)
             ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(171,2-181,20)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Tm_refine_2c878959a795bc9dfd85933a471e4b9c)
                ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(171,2-181,20)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 Tm_refine_2c878959a795bc9dfd85933a471e4b9c)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(171,2-181,20)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(171,2-181,20)
                    (ApplyTT @x1 @x4)))
                  :qid @query.28)))
               :qid @query.27)))
            :qid @query.26))))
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

; QUERY ID: (FStar.FiniteSet.Base.length_zero_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.insert (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.singleton (Term Term) Term)
(declare-fun FStar.FiniteSet.Base.singleton_contains_argument_fact (Dummy_sort) Term)
(declare-fun Tm_abs_11dd68a27de5bc7921b7688c62ed6181 (Term) Term)
(declare-fun Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628 () Term)
(declare-fun Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c (Term Term Term) Term)
; Equation for FStar.FiniteSet.Base.singleton_contains_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
     (FStar.FiniteSet.Base.singleton_contains_argument_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
      (FStar.FiniteSet.Base.singleton_contains_argument_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.singleton_contains_argument_fact))
  :named defn_equation_FStar.FiniteSet.Base.singleton_contains_argument_fact))
; Equation for FStar.FiniteSet.Base.insert
;;; Fact-ids: Name FStar.FiniteSet.Base.insert; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(85,4-85,10); use=FStar.FiniteSet.Base.fst(85,4-85,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.insert @x0 @x1 @x2)
     (FStar.FiniteSet.Base.intro_set
      @x0
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       U_zero
       @x0
       (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
       (Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c @x0 @x1 @x2))
      (FStar.Ghost.hide
       U_zero
       (Prims.list U_zero @x0)
       (Prims.Cons U_zero @x0 @x1 (FStar.FiniteSet.Base.set_as_list @x0 @x2)))))
    :pattern ((FStar.FiniteSet.Base.insert @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.insert))
  :named equation_FStar.FiniteSet.Base.insert))
; Equation for FStar.FiniteSet.Base.singleton
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(92,4-92,13); use=FStar.FiniteSet.Base.fst(92,4-92,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.FiniteSet.Base.singleton @x0 @x1)
     (FStar.FiniteSet.Base.insert @x0 @x1 (FStar.FiniteSet.Base.emptyset @x0)))
    :pattern ((FStar.FiniteSet.Base.singleton @x0 @x1))
    :qid equation_FStar.FiniteSet.Base.singleton))
  :named equation_FStar.FiniteSet.Base.singleton))
; Equation for FStar.FiniteSet.Base.singleton_contains_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
      (FStar.FiniteSet.Base.singleton_contains_argument_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(184,2-184,70); use=FStar.FiniteSet.Base.fsti(184,2-184,70)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(184,51-184,70); use=FStar.FiniteSet.Base.fsti(184,51-184,70)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x2 (FStar.FiniteSet.Base.singleton @x1 @x2))))
       :pattern ((FStar.FiniteSet.Base.singleton @x1 @x2))
       :qid equation_FStar.FiniteSet.Base.singleton_contains_argument_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
      (FStar.FiniteSet.Base.singleton_contains_argument_fact @u0))
    :qid equation_FStar.FiniteSet.Base.singleton_contains_argument_fact))
  :named equation_FStar.FiniteSet.Base.singleton_contains_argument_fact))
; interpretation_Tm_abs_11dd68a27de5bc7921b7688c62ed6181
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(184,21-184,70); use=FStar.FiniteSet.Base.fsti(184,21-184,70)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_11dd68a27de5bc7921b7688c62ed6181 @x1) @x0)
     (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.singleton @x1 @x0))))
    :pattern ((ApplyTT (Tm_abs_11dd68a27de5bc7921b7688c62ed6181 @x1) @x0))
    :qid interpretation_Tm_abs_11dd68a27de5bc7921b7688c62ed6181))
  :named interpretation_Tm_abs_11dd68a27de5bc7921b7688c62ed6181))
; interpretation_Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(184,21-184,70); use=FStar.FiniteSet.Base.fsti(184,21-184,70)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628 @x0)
     (Prims.l_Forall U_zero @x0 (Tm_abs_11dd68a27de5bc7921b7688c62ed6181 @x0)))
    :pattern ((ApplyTT Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628 @x0))
    :qid interpretation_Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628))
  :named interpretation_Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628))
; interpretation_Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c
;;; Fact-ids: Name FStar.FiniteSet.Base.insert; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(86,33-86,47); use=FStar.FiniteSet.Base.fst(86,33-86,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c @x1 @x2 @x3) @x0)
     (Prims.op_BarBar (Prims.op_Equality @x1 @x2 @x0) (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c))
  :named interpretation_Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628))
   ;; def=FStar.FiniteSet.Base.fsti(184,2-184,70); use=FStar.FiniteSet.Base.fsti(184,2-184,70)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(184,51-184,70); use=FStar.FiniteSet.Base.fsti(184,51-184,70)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x1 (FStar.FiniteSet.Base.singleton @x0 @x1))))
     :pattern ((FStar.FiniteSet.Base.singleton @x0 @x1))
     :qid l_quant_interp_30794e6397dcfc44a9394776c28c62ed)))
  :named l_quant_interp_30794e6397dcfc44a9394776c28c62ed))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(85,4-85,10); use=FStar.FiniteSet.Base.fst(85,4-85,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.insert @x0 @x1 @x2) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.insert @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.insert))
  :named typing_FStar.FiniteSet.Base.insert))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(92,4-92,13); use=FStar.FiniteSet.Base.fst(92,4-92,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
     (HasType (FStar.FiniteSet.Base.singleton @x0 @x1) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.singleton @x0 @x1))
    :qid typing_FStar.FiniteSet.Base.singleton))
  :named typing_FStar.FiniteSet.Base.singleton))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.singleton_contains_argument_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.singleton_contains_argument_fact @u0))
    :qid typing_FStar.FiniteSet.Base.singleton_contains_argument_fact))
  :named typing_FStar.FiniteSet.Base.singleton_contains_argument_fact))
; typing_Tm_abs_11dd68a27de5bc7921b7688c62ed6181
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(184,21-184,70); use=FStar.FiniteSet.Base.fsti(184,21-184,70)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_11dd68a27de5bc7921b7688c62ed6181 @x0)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_11dd68a27de5bc7921b7688c62ed6181 @x0))
    :qid typing_Tm_abs_11dd68a27de5bc7921b7688c62ed6181))
  :named typing_Tm_abs_11dd68a27de5bc7921b7688c62ed6181))
; typing_Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628))
; typing_Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c
;;; Fact-ids: Name FStar.FiniteSet.Base.insert; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(86,33-86,47); use=FStar.FiniteSet.Base.fst(86,33-86,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c @x0 @x1 @x2)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c @x0 @x1 @x2))
    :qid typing_Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c))
  :named typing_Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.singleton_contains_argument_fact ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let singleton_contains_argument_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(185,2-185,4)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(184,8-184,42); use=FStar.FiniteSet.Base.fst(185,2-185,4)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(184,8-184,42); use=FStar.FiniteSet.Base.fst(185,2-185,4)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(184,8-184,42); use=FStar.FiniteSet.Base.fst(185,2-185,4)
                (FStar.FiniteSet.Base.singleton_contains_argument_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(185,2-185,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(185,2-185,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(185,2-185,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(185,2-185,4)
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

; QUERY ID: (FStar.FiniteSet.Base.singleton_contains_argument_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.singleton_contains_fact (Dummy_sort) Term)
(declare-fun Tm_abs_05821454cc07a24e57af36af72bac3a0 () Term)
(declare-fun Tm_abs_0f4a32ad9456ff91123b405452dfaa6a (Term Term) Term)
(declare-fun Tm_abs_2a3837894fdc8929527d9eee51fb4d65 (Term) Term)
; Equation for FStar.FiniteSet.Base.singleton_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
     (FStar.FiniteSet.Base.singleton_contains_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_05821454cc07a24e57af36af72bac3a0))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
      (FStar.FiniteSet.Base.singleton_contains_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.singleton_contains_fact))
  :named defn_equation_FStar.FiniteSet.Base.singleton_contains_fact))
; Equation for FStar.FiniteSet.Base.singleton_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
      (FStar.FiniteSet.Base.singleton_contains_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(191,2-191,97); use=FStar.FiniteSet.Base.fsti(191,2-191,97)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(191,66-191,97); use=FStar.FiniteSet.Base.fsti(191,66-191,97)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(191,66-191,85); use=FStar.FiniteSet.Base.fsti(191,66-191,85)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x3 (FStar.FiniteSet.Base.singleton @x1 @x2)))
         ;; def=FStar.FiniteSet.Base.fsti(191,91-191,97); use=FStar.FiniteSet.Base.fsti(191,91-191,97)
         (= @x2 @x3)))
       :pattern ((FStar.FiniteSet.Base.mem @x1 @x3 (FStar.FiniteSet.Base.singleton @x1 @x2)))
       :qid equation_FStar.FiniteSet.Base.singleton_contains_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
      (FStar.FiniteSet.Base.singleton_contains_fact @u0))
    :qid equation_FStar.FiniteSet.Base.singleton_contains_fact))
  :named equation_FStar.FiniteSet.Base.singleton_contains_fact))
; interpretation_Tm_abs_05821454cc07a24e57af36af72bac3a0
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(191,21-191,97); use=FStar.FiniteSet.Base.fsti(191,21-191,97)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_05821454cc07a24e57af36af72bac3a0 @x0)
     (Prims.l_Forall U_zero @x0 (Tm_abs_2a3837894fdc8929527d9eee51fb4d65 @x0)))
    :pattern ((ApplyTT Tm_abs_05821454cc07a24e57af36af72bac3a0 @x0))
    :qid interpretation_Tm_abs_05821454cc07a24e57af36af72bac3a0))
  :named interpretation_Tm_abs_05821454cc07a24e57af36af72bac3a0))
; interpretation_Tm_abs_0f4a32ad9456ff91123b405452dfaa6a
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(191,28-191,97); use=FStar.FiniteSet.Base.fsti(191,28-191,97)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0f4a32ad9456ff91123b405452dfaa6a @x1 @x2) @x0)
     (Prims.l_iff
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.singleton @x1 @x2)))
      (Prims.eq2 U_zero @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_0f4a32ad9456ff91123b405452dfaa6a @x1 @x2) @x0))
    :qid interpretation_Tm_abs_0f4a32ad9456ff91123b405452dfaa6a))
  :named interpretation_Tm_abs_0f4a32ad9456ff91123b405452dfaa6a))
; interpretation_Tm_abs_2a3837894fdc8929527d9eee51fb4d65
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(191,28-191,97); use=FStar.FiniteSet.Base.fsti(191,28-191,97)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_2a3837894fdc8929527d9eee51fb4d65 @x1) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_0f4a32ad9456ff91123b405452dfaa6a @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_2a3837894fdc8929527d9eee51fb4d65 @x1) @x0))
    :qid interpretation_Tm_abs_2a3837894fdc8929527d9eee51fb4d65))
  :named interpretation_Tm_abs_2a3837894fdc8929527d9eee51fb4d65))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_05821454cc07a24e57af36af72bac3a0))
   ;; def=FStar.FiniteSet.Base.fsti(191,2-191,97); use=FStar.FiniteSet.Base.fsti(191,2-191,97)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(191,66-191,97); use=FStar.FiniteSet.Base.fsti(191,66-191,97)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(191,66-191,85); use=FStar.FiniteSet.Base.fsti(191,66-191,85)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 (FStar.FiniteSet.Base.singleton @x0 @x1)))
       ;; def=FStar.FiniteSet.Base.fsti(191,91-191,97); use=FStar.FiniteSet.Base.fsti(191,91-191,97)
       (= @x1 @x2)))
     :pattern ((FStar.FiniteSet.Base.mem @x0 @x2 (FStar.FiniteSet.Base.singleton @x0 @x1)))
     :qid l_quant_interp_257131be6c25f195102f3b53a86ff3c1)))
  :named l_quant_interp_257131be6c25f195102f3b53a86ff3c1))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.singleton_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.singleton_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.singleton_contains_fact))
  :named typing_FStar.FiniteSet.Base.singleton_contains_fact))
; typing_Tm_abs_05821454cc07a24e57af36af72bac3a0
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_05821454cc07a24e57af36af72bac3a0 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_05821454cc07a24e57af36af72bac3a0))
; typing_Tm_abs_0f4a32ad9456ff91123b405452dfaa6a
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(191,28-191,97); use=FStar.FiniteSet.Base.fsti(191,28-191,97)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_0f4a32ad9456ff91123b405452dfaa6a @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_0f4a32ad9456ff91123b405452dfaa6a @x0 @x1))
    :qid typing_Tm_abs_0f4a32ad9456ff91123b405452dfaa6a))
  :named typing_Tm_abs_0f4a32ad9456ff91123b405452dfaa6a))
; typing_Tm_abs_2a3837894fdc8929527d9eee51fb4d65
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(191,28-191,97); use=FStar.FiniteSet.Base.fsti(191,28-191,97)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_2a3837894fdc8929527d9eee51fb4d65 @x0)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_2a3837894fdc8929527d9eee51fb4d65 @x0))
    :qid typing_Tm_abs_2a3837894fdc8929527d9eee51fb4d65))
  :named typing_Tm_abs_2a3837894fdc8929527d9eee51fb4d65))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.singleton_contains_fact ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let singleton_contains_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(189,2-189,4)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(188,8-188,33); use=FStar.FiniteSet.Base.fst(189,2-189,4)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(188,8-188,33); use=FStar.FiniteSet.Base.fst(189,2-189,4)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(188,8-188,33); use=FStar.FiniteSet.Base.fst(189,2-189,4)
                (FStar.FiniteSet.Base.singleton_contains_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(189,2-189,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(189,2-189,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(189,2-189,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(189,2-189,4)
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

; QUERY ID: (FStar.FiniteSet.Base.singleton_contains_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.__proj__Cons__item__tl (Universe Term Term) Term)
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.Cons_@tl @x2))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@tl))
  :named proj_equation_Prims.Cons_@tl))
; free var typing
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid typing_Prims.__proj__Cons__item__tl))
  :named typing_Prims.__proj__Cons__item__tl))
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; r : a (a)
(declare-fun x_157b99e815dc43d99415725267e9c452_1 () Term)
; binder_x_157b99e815dc43d99415725267e9c452_1
;;; Fact-ids: 
(assert
 (! (HasType x_157b99e815dc43d99415725267e9c452_1 x_9cd1733a5204f989dbb2f01d5984df93_0)
  :named binder_x_157b99e815dc43d99415725267e9c452_1))
; xs : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_2 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_2
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_2))
; Uninterpreted function symbol for impure function
(declare-fun FStar.FiniteSet.Base.singleton_cardinality_helper (Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.FiniteSet.Base.singleton_cardinality_helper@tok () Term)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.List.Tot.Base.mem r xs /\ (forall (x: a). FStar.List.Tot.Base.mem x xs <==> x = r) /\
;   (forall (pure_result: Prims.unit). FStar.FiniteSet.Base.remove_repeats xs == [r] ==> p pure_result
;   ) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Cons? xs && Nil? xs.tl) /\ ~(Cons? xs) ==> Prims.l_False) /\
;       (forall (b: a). xs == [b] ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Cons? xs && Nil? xs.tl) ==>
;         (forall (b: a) (b: Prims.list a).
;             xs == b :: b ==>
;             Cons? b /\
;             (forall (any_result: Prims.list a).
;                 b == any_result ==>
;                 (forall (any_result: a).
;                     b.hd == any_result ==>
;                     (forall (any_result: Prims.bool).
;                         b.hd = r == any_result ==>
;                         (forall (any_result: Prims.prop).
;                             b.hd = r == any_result ==>
;                             b.hd = r /\
;                             (forall (pure_result: Prims.unit).
;                                 b.hd = r ==>
;                                 (a << a \/ (r << r \/ b << xs)) /\
;                                 (forall (any_result: Prims.list a).
;                                     b == any_result ==>
;                                     FStar.List.Tot.Base.mem r b /\
;                                     (forall (x: a). FStar.List.Tot.Base.mem x b <==> x = r) /\
;                                     (forall (pure_result: Prims.unit).
;                                         FStar.FiniteSet.Base.remove_repeats b == [r] ==>
;                                         k pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec singleton_cardinality_helper’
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
   ;; def=FStar.FiniteSet.Base.fst(194,2-198,39); use=FStar.FiniteSet.Base.fst(194,2-198,39)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.FiniteSet.Base.fst(192,18-192,30); use=FStar.FiniteSet.Base.fst(194,2-198,39)
       (BoxBool_proj_0
        (FStar.List.Tot.Base.mem
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_157b99e815dc43d99415725267e9c452_1
         x_b7e5de572d8603e64ece0cd9fa03750b_2))
       ;; def=FStar.FiniteSet.Base.fst(192,34-192,69); use=FStar.FiniteSet.Base.fst(194,2-198,39)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
          ;; def=FStar.FiniteSet.Base.fst(192,45-192,68); use=FStar.FiniteSet.Base.fst(194,2-198,39)
          (iff
           ;; def=FStar.FiniteSet.Base.fst(192,45-192,57); use=FStar.FiniteSet.Base.fst(194,2-198,39)
           (BoxBool_proj_0
            (FStar.List.Tot.Base.mem
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x1
             x_b7e5de572d8603e64ece0cd9fa03750b_2))
           ;; def=FStar.FiniteSet.Base.fst(192,63-192,68); use=FStar.FiniteSet.Base.fst(194,2-198,39)
           (= @x1 x_157b99e815dc43d99415725267e9c452_1)))
         :qid @query.1))
       ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(194,2-198,39)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.FiniteSet.Base.fst(193,18-193,42); use=FStar.FiniteSet.Base.fst(194,2-198,39)
           (or
            label_2
            ;; def=FStar.FiniteSet.Base.fst(193,18-193,42); use=FStar.FiniteSet.Base.fst(194,2-198,39)
            (=
             (FStar.FiniteSet.Base.remove_repeats
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_b7e5de572d8603e64ece0cd9fa03750b_2)
             (Prims.Cons
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_157b99e815dc43d99415725267e9c452_1
              (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(194,2-198,39)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(194,2-198,39)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(194,2-198,39)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(194,2-198,39)
            (ApplyTT @x0 @x1)))
         :qid @query.2)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.FiniteSet.Base.fst(194,2-198,39)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.FiniteSet.Base.fst(194,2-198,39)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.FiniteSet.Base.fst(194,2-198,39)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.FiniteSet.Base.fst(194,2-198,39)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(194,2-198,39)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(194,2-198,39)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.4)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(194,2-198,39)
         (and
          (implies
           ;; def=FStar.FiniteSet.Base.fst(191,58-198,39); use=FStar.FiniteSet.Base.fst(194,2-198,39)
           (and
            ;; def=FStar.FiniteSet.Base.fst(194,2-198,39); use=FStar.FiniteSet.Base.fst(194,2-198,39)
            (not
             ;; def=FStar.FiniteSet.Base.fst(194,2-198,39); use=FStar.FiniteSet.Base.fst(194,2-198,39)
             (and
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2))
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                (Prims.__proj__Cons__item__tl
                 U_zero
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
            ;; def=FStar.FiniteSet.Base.fst(191,58-191,60); use=FStar.FiniteSet.Base.fst(194,8-194,10)
            (not
             ;; def=FStar.FiniteSet.Base.fst(191,58-191,60); use=FStar.FiniteSet.Base.fst(194,8-194,10)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_2))))
           label_3)
          ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(194,2-198,39)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
              ;; def=FStar.FiniteSet.Base.fst(191,58-195,7); use=FStar.FiniteSet.Base.fst(194,8-195,7)
              (=
               x_b7e5de572d8603e64ece0cd9fa03750b_2
               (Prims.Cons
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                @x2
                (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(194,2-198,39)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Prims.unit)
                ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                (Valid
                 ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                 (ApplyTT @x1 @x3)))
               :qid @query.6)))
            :qid @query.5))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.FiniteSet.Base.fst(194,2-198,39)
           (not
            ;; def=FStar.FiniteSet.Base.fst(194,2-198,39); use=FStar.FiniteSet.Base.fst(194,2-198,39)
            (and
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_2))
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               (Prims.__proj__Cons__item__tl
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
           ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(194,2-198,39)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
              ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(194,2-198,39)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                  ;; def=FStar.FiniteSet.Base.fst(191,58-196,12); use=FStar.FiniteSet.Base.fst(194,8-196,12)
                  (=
                   x_b7e5de572d8603e64ece0cd9fa03750b_2
                   (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                 (and
                  ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(197,23-197,25)
                  (or
                   label_4
                   ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(197,23-197,25)
                   (BoxBool_proj_0
                    (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x3)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                      ;; def=Prims.fst(578,4-578,8); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                      (= @x3 @x4))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 x_9cd1733a5204f989dbb2f01d5984df93_0)
                         ;; def=FStar.FiniteSet.Base.fst(194,2-198,39); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                         (=
                          (Prims.__proj__Cons__item__hd
                           U_zero
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           @x3)
                          @x5))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.bool)
                            ;; def=Prims.fst(165,9-165,10); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                            (=
                             (Prims.op_Equality
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              (Prims.__proj__Cons__item__hd
                               U_zero
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               @x3)
                              x_157b99e815dc43d99415725267e9c452_1)
                             @x6))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 Prims.prop)
                               ;; def=Prims.fst(620,13-620,14); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                               (=
                                (Prims.b2t
                                 (Prims.op_Equality
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  (Prims.__proj__Cons__item__hd
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   @x3)
                                  x_157b99e815dc43d99415725267e9c452_1))
                                @x7))
                              ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(197,6-197,12)
                              (and
                               ;; def=FStar.FiniteSet.Base.fst(197,13-197,30); use=FStar.FiniteSet.Base.fst(197,6-197,12)
                               (or
                                label_5
                                ;; def=FStar.FiniteSet.Base.fst(197,13-197,30); use=FStar.FiniteSet.Base.fst(197,6-197,12)
                                (=
                                 (Prims.__proj__Cons__item__hd
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x3)
                                 x_157b99e815dc43d99415725267e9c452_1))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(197,6-197,12)
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType @x8 Prims.unit)
                                   ;; def=FStar.FiniteSet.Base.fst(197,13-197,30); use=FStar.FiniteSet.Base.fst(197,6-197,12)
                                   (=
                                    (Prims.__proj__Cons__item__hd
                                     U_zero
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x3)
                                    x_157b99e815dc43d99415725267e9c452_1))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                                  (and
                                   ;; def=FStar.FiniteSet.Base.fst(191,39-198,39); use=FStar.FiniteSet.Base.fst(198,37-198,39)
                                   (or
                                    label_6
                                    ;; def=FStar.FiniteSet.Base.fst(194,2-198,39); use=FStar.FiniteSet.Base.fst(198,37-198,39)
                                    (Valid
                                     ;; def=FStar.FiniteSet.Base.fst(194,2-198,39); use=FStar.FiniteSet.Base.fst(198,37-198,39)
                                     (Prims.precedes
                                      (U_succ U_zero)
                                      (U_succ U_zero)
                                      Prims.eqtype
                                      Prims.eqtype
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_9cd1733a5204f989dbb2f01d5984df93_0))
                                    ;; def=FStar.FiniteSet.Base.fst(194,2-198,39); use=FStar.FiniteSet.Base.fst(198,37-198,39)
                                    (Valid
                                     ;; def=FStar.FiniteSet.Base.fst(194,2-198,39); use=FStar.FiniteSet.Base.fst(198,37-198,39)
                                     (Prims.precedes
                                      U_zero
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_157b99e815dc43d99415725267e9c452_1
                                      x_157b99e815dc43d99415725267e9c452_1))
                                    ;; def=FStar.FiniteSet.Base.fst(194,2-198,39); use=FStar.FiniteSet.Base.fst(198,37-198,39)
                                    (Valid
                                     ;; def=FStar.FiniteSet.Base.fst(194,2-198,39); use=FStar.FiniteSet.Base.fst(198,37-198,39)
                                     (Prims.precedes
                                      U_zero
                                      U_zero
                                      (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                      (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                      @x3
                                      x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x9
                                        (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                                       ;; def=FStar.FiniteSet.Base.fst(191,58-196,12); use=FStar.FiniteSet.Base.fst(194,2-198,39)
                                       (= @x3 @x9))
                                      ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(198,6-198,34)
                                      (and
                                       ;; def=FStar.FiniteSet.Base.fst(192,18-192,30); use=FStar.FiniteSet.Base.fst(198,6-198,34)
                                       (or
                                        label_7
                                        ;; def=FStar.FiniteSet.Base.fst(192,18-192,30); use=FStar.FiniteSet.Base.fst(198,6-198,34)
                                        (BoxBool_proj_0
                                         (FStar.List.Tot.Base.mem
                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                          x_157b99e815dc43d99415725267e9c452_1
                                          @x3)))
                                       ;; def=FStar.FiniteSet.Base.fst(192,34-192,69); use=FStar.FiniteSet.Base.fst(198,6-198,34)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (HasType @x10 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                          ;; def=FStar.FiniteSet.Base.fst(192,45-192,68); use=FStar.FiniteSet.Base.fst(198,6-198,34)
                                          (or
                                           label_8
                                           ;; def=FStar.FiniteSet.Base.fst(192,45-192,68); use=FStar.FiniteSet.Base.fst(198,6-198,34)
                                           (iff
                                            ;; def=FStar.FiniteSet.Base.fst(192,45-192,57); use=FStar.FiniteSet.Base.fst(198,6-198,34)
                                            (BoxBool_proj_0
                                             (FStar.List.Tot.Base.mem
                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                              @x10
                                              @x3))
                                            ;; def=FStar.FiniteSet.Base.fst(192,63-192,68); use=FStar.FiniteSet.Base.fst(198,6-198,34)
                                            (= @x10 x_157b99e815dc43d99415725267e9c452_1))))
                                         :qid @query.15))
                                       ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(198,6-198,34)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType @x10 Prims.unit)
                                           ;; def=FStar.FiniteSet.Base.fst(193,18-193,42); use=FStar.FiniteSet.Base.fst(198,6-198,34)
                                           (=
                                            (FStar.FiniteSet.Base.remove_repeats
                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                             @x3)
                                            (Prims.Cons
                                             U_zero
                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                             x_157b99e815dc43d99415725267e9c452_1
                                             (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
                                          ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(198,6-198,34)
                                          (Valid
                                           ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(198,6-198,34)
                                           (ApplyTT @x1 @x10)))
                                         :qid @query.16))))
                                     :qid @query.14))))
                                 :qid @query.13))))
                             :qid @query.12)))
                          :qid @query.11)))
                       :qid @query.10)))
                    :qid @query.9))))
                :qid @query.8)))
             :qid @query.7)))))
        :qid @query.3)))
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

; QUERY ID: (FStar.FiniteSet.Base.singleton_cardinality_helper, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.singleton_cardinality_fact (Dummy_sort) Term)
(declare-fun Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b (Term) Term)
(declare-fun Tm_abs_ded3021ca860463767f9f68f262fc957 () Term)
; Equation for FStar.FiniteSet.Base.singleton_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
     (FStar.FiniteSet.Base.singleton_cardinality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_ded3021ca860463767f9f68f262fc957))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
      (FStar.FiniteSet.Base.singleton_cardinality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.singleton_cardinality_fact))
  :named defn_equation_FStar.FiniteSet.Base.singleton_cardinality_fact))
; Equation for FStar.FiniteSet.Base.singleton_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
      (FStar.FiniteSet.Base.singleton_cardinality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(198,2-198,94); use=FStar.FiniteSet.Base.fsti(198,2-198,94)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(198,65-198,94); use=FStar.FiniteSet.Base.fsti(198,65-198,94)
        (=
         (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.singleton @x1 @x2))
         (BoxInt 1)))
       :pattern ((FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.singleton @x1 @x2)))
       :qid equation_FStar.FiniteSet.Base.singleton_cardinality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
      (FStar.FiniteSet.Base.singleton_cardinality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.singleton_cardinality_fact))
  :named equation_FStar.FiniteSet.Base.singleton_cardinality_fact))
; interpretation_Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(198,21-198,94); use=FStar.FiniteSet.Base.fsti(198,21-198,94)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b @x1) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.int
       (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.singleton @x1 @x0))
       (BoxInt 1))))
    :pattern ((ApplyTT (Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b @x1) @x0))
    :qid interpretation_Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b))
  :named interpretation_Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b))
; interpretation_Tm_abs_ded3021ca860463767f9f68f262fc957
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(198,21-198,94); use=FStar.FiniteSet.Base.fsti(198,21-198,94)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_ded3021ca860463767f9f68f262fc957 @x0)
     (Prims.l_Forall U_zero @x0 (Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b @x0)))
    :pattern ((ApplyTT Tm_abs_ded3021ca860463767f9f68f262fc957 @x0))
    :qid interpretation_Tm_abs_ded3021ca860463767f9f68f262fc957))
  :named interpretation_Tm_abs_ded3021ca860463767f9f68f262fc957))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_ded3021ca860463767f9f68f262fc957))
   ;; def=FStar.FiniteSet.Base.fsti(198,2-198,94); use=FStar.FiniteSet.Base.fsti(198,2-198,94)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(198,65-198,94); use=FStar.FiniteSet.Base.fsti(198,65-198,94)
      (= (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.singleton @x0 @x1)) (BoxInt 1)))
     :pattern ((FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.singleton @x0 @x1)))
     :qid l_quant_interp_aca73c3fd3416cb6127697d980cd3b3e)))
  :named l_quant_interp_aca73c3fd3416cb6127697d980cd3b3e))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.singleton_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.singleton_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.singleton_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.singleton_cardinality_fact))
; typing_Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(198,21-198,94); use=FStar.FiniteSet.Base.fsti(198,21-198,94)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b @x0)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b @x0))
    :qid typing_Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b))
  :named typing_Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b))
; typing_Tm_abs_ded3021ca860463767f9f68f262fc957
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_ded3021ca860463767f9f68f262fc957 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_ded3021ca860463767f9f68f262fc957))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; s: set a -> Prims.GTot nat
(declare-fun Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 (Term) Term)
; kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@x0 Term))
   (! (HasType (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x2)))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named FStar.FiniteSet.Base_pre_typing_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
; interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x1))
     ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
     (forall ((@x2 Term))
      (! (implies (HasType @x2 (FStar.FiniteSet.Base.set @x1)) (HasType (ApplyTT @x0 @x2) Prims.nat))
       :pattern ((ApplyTT @x0 @x2))
       :qid FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x1)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
(declare-fun Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 (Term) Term)
; typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(68,2-68,28); use=FStar.FiniteSet.Base.fst(68,2-68,28)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x0)
     (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0))
    :pattern ((Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x0))
    :qid typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
  :named typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
; interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(68,2-68,28); use=FStar.FiniteSet.Base.fst(68,2-68,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x1) @x0)
     (FStar.List.Tot.Base.length U_zero @x1 (FStar.FiniteSet.Base.set_as_list @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x1) @x0))
    :qid interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
  :named interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.FiniteSet.Base.cardinality@tok))
  :named @kick_partial_app_583621cd1cf3ee83dc07a560ed54e3d3))
(declare-fun Tm_refine_394e2bde65709f1838b85a305875046f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(202,2-206,3); use=FStar.FiniteSet.Base.fst(202,2-206,3)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_394e2bde65709f1838b85a305875046f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_394e2bde65709f1838b85a305875046f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_394e2bde65709f1838b85a305875046f))
  :named refinement_kinding_Tm_refine_394e2bde65709f1838b85a305875046f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(202,2-206,3); use=FStar.FiniteSet.Base.fst(202,2-206,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_394e2bde65709f1838b85a305875046f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(202,2-206,3); use=FStar.FiniteSet.Base.fst(202,2-206,3)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x2)
         ;; def=FStar.FiniteSet.Base.fst(202,39-202,68); use=FStar.FiniteSet.Base.fst(202,2-206,3)
         (=
          (FStar.FiniteSet.Base.cardinality @x2 (FStar.FiniteSet.Base.singleton @x2 @x3))
          (BoxInt 1)))
        :qid refinement_interpretation_Tm_refine_394e2bde65709f1838b85a305875046f.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_394e2bde65709f1838b85a305875046f @x2)))
    :qid refinement_interpretation_Tm_refine_394e2bde65709f1838b85a305875046f))
  :named refinement_interpretation_Tm_refine_394e2bde65709f1838b85a305875046f))
; haseq for Tm_refine_394e2bde65709f1838b85a305875046f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(202,2-206,3); use=FStar.FiniteSet.Base.fst(202,2-206,3)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_394e2bde65709f1838b85a305875046f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_394e2bde65709f1838b85a305875046f @x0))))
    :qid haseqTm_refine_394e2bde65709f1838b85a305875046f))
  :named haseqTm_refine_394e2bde65709f1838b85a305875046f))
; x: eqtype -> squash (forall (r: x). cardinality (singleton r) = 1)
(declare-fun Tm_arrow_ee52f1daa46926b815cefa75636f8f67 () Term)
; kinding_Tm_arrow_ee52f1daa46926b815cefa75636f8f67
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_ee52f1daa46926b815cefa75636f8f67 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_ee52f1daa46926b815cefa75636f8f67))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(202,23-202,29); use=FStar.FiniteSet.Base.fst(202,2-206,3)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_ee52f1daa46926b815cefa75636f8f67)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_ee52f1daa46926b815cefa75636f8f67))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_ee52f1daa46926b815cefa75636f8f67))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_ee52f1daa46926b815cefa75636f8f67))
; interpretation_Tm_arrow_ee52f1daa46926b815cefa75636f8f67
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(202,23-202,29); use=FStar.FiniteSet.Base.fst(202,2-206,3)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ee52f1daa46926b815cefa75636f8f67)
     (and
      ;; def=FStar.FiniteSet.Base.fst(202,23-202,29); use=FStar.FiniteSet.Base.fst(202,2-206,3)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_394e2bde65709f1838b85a305875046f @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_ee52f1daa46926b815cefa75636f8f67.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_ee52f1daa46926b815cefa75636f8f67))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_ee52f1daa46926b815cefa75636f8f67))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_ee52f1daa46926b815cefa75636f8f67))
(declare-fun Tm_refine_ba78b4c3799eae649a45df6190fd5fcb () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_ba78b4c3799eae649a45df6190fd5fcb (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ba78b4c3799eae649a45df6190fd5fcb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(202,2-206,3)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ba78b4c3799eae649a45df6190fd5fcb)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(202,2-206,3)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.eqtype)
         ;; def=FStar.FiniteSet.Base.fst(202,2-206,3); use=FStar.FiniteSet.Base.fst(202,2-206,3)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 @x2)
            ;; def=FStar.FiniteSet.Base.fst(202,39-202,68); use=FStar.FiniteSet.Base.fst(202,2-206,3)
            (=
             (FStar.FiniteSet.Base.cardinality @x2 (FStar.FiniteSet.Base.singleton @x2 @x3))
             (BoxInt 1)))
           :qid refinement_interpretation_Tm_refine_ba78b4c3799eae649a45df6190fd5fcb.2)))
        :qid refinement_interpretation_Tm_refine_ba78b4c3799eae649a45df6190fd5fcb.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ba78b4c3799eae649a45df6190fd5fcb))
    :qid refinement_interpretation_Tm_refine_ba78b4c3799eae649a45df6190fd5fcb))
  :named refinement_interpretation_Tm_refine_ba78b4c3799eae649a45df6190fd5fcb))
; haseq for Tm_refine_ba78b4c3799eae649a45df6190fd5fcb
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ba78b4c3799eae649a45df6190fd5fcb))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_ba78b4c3799eae649a45df6190fd5fcb))

; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.singleton_cardinality_fact ==> p pure_result) ==>
;     (forall (a: Prims.eqtype).
;         (* - Could not prove post-condition *)
;         forall (r: a).
;           (* - Could not prove post-condition *)
;           forall (pure_result: Prims.unit).
;             (fun s ->
;                 FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list s)
;                 <:
;                 Prims.GTot Prims.nat) ==
;             FStar.FiniteSet.Base.cardinality ==>
;             (forall (any_result: Prims.list a).
;                 FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.singleton r) == any_result ==>
;                 FStar.List.Tot.Base.mem r
;                   (FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.singleton r)) /\
;                 (forall (x: a).
;                     FStar.List.Tot.Base.mem x
;                       (FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.singleton r)) <==>
;                     x = r) /\
;                 (forall (pure_result: Prims.unit).
;                     FStar.FiniteSet.Base.remove_repeats (FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.singleton
;                               r)) ==
;                     [r] ==>
;                     FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.singleton r) = 1))) /\
;     (forall (any_result:
;         (x: Prims.eqtype
;             -> Prims.squash (forall (r: x).
;                     FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.singleton r) = 1)))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype) (r: x).
;               FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.singleton r) = 1))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype) (r: x).
;               FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.singleton r) = 1)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let singleton_cardinality_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(202,2-206,3)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(201,8-201,36); use=FStar.FiniteSet.Base.fst(202,2-206,3)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(201,8-201,36); use=FStar.FiniteSet.Base.fst(202,2-206,3)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(201,8-201,36); use=FStar.FiniteSet.Base.fst(202,2-206,3)
                (FStar.FiniteSet.Base.singleton_cardinality_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(202,2-206,3)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(202,2-206,3)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(202,2-206,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(202,2-206,3)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(202,2-206,3)
         (and
          ;; def=FStar.FiniteSet.Base.fst(202,2-206,3); use=FStar.FiniteSet.Base.fst(202,2-206,3)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.eqtype)
             ;; def=FStar.FiniteSet.Base.fst(202,2-206,3); use=FStar.FiniteSet.Base.fst(202,2-206,3)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 @x2)
                ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(204,4-204,17)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.unit)
                    ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.FiniteSet.Base.fst(204,4-204,17)
                    (=
                     (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x2)
                     (ApplyTT FStar.FiniteSet.Base.cardinality@tok @x2)))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(203,7-206,3)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 (Prims.list U_zero @x2))
                       ;; def=FStar.FiniteSet.Base.fst(191,58-205,62); use=FStar.FiniteSet.Base.fst(203,7-206,3)
                       (=
                        (FStar.FiniteSet.Base.set_as_list
                         @x2
                         (FStar.FiniteSet.Base.singleton @x2 @x3))
                        @x5))
                      ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(205,4-205,32)
                      (and
                       ;; def=FStar.FiniteSet.Base.fst(192,18-192,30); use=FStar.FiniteSet.Base.fst(205,4-205,32)
                       (or
                        label_3
                        ;; def=FStar.FiniteSet.Base.fst(192,18-192,30); use=FStar.FiniteSet.Base.fst(205,4-205,32)
                        (BoxBool_proj_0
                         (FStar.List.Tot.Base.mem
                          @x2
                          @x3
                          (FStar.FiniteSet.Base.set_as_list
                           @x2
                           (FStar.FiniteSet.Base.singleton @x2 @x3)))))
                       ;; def=FStar.FiniteSet.Base.fst(192,34-192,69); use=FStar.FiniteSet.Base.fst(205,4-205,32)
                       (forall ((@x6 Term))
                        (! (implies
                          (HasType @x6 @x2)
                          ;; def=FStar.FiniteSet.Base.fst(192,45-192,68); use=FStar.FiniteSet.Base.fst(205,4-205,32)
                          (or
                           label_4
                           ;; def=FStar.FiniteSet.Base.fst(192,45-192,68); use=FStar.FiniteSet.Base.fst(205,4-205,32)
                           (iff
                            ;; def=FStar.FiniteSet.Base.fst(192,45-192,57); use=FStar.FiniteSet.Base.fst(205,4-205,32)
                            (BoxBool_proj_0
                             (FStar.List.Tot.Base.mem
                              @x2
                              @x6
                              (FStar.FiniteSet.Base.set_as_list
                               @x2
                               (FStar.FiniteSet.Base.singleton @x2 @x3))))
                            ;; def=FStar.FiniteSet.Base.fst(192,63-192,68); use=FStar.FiniteSet.Base.fst(205,4-205,32)
                            (= @x6 @x3))))
                         :qid @query.7))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(205,4-205,32)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 Prims.unit)
                           ;; def=FStar.FiniteSet.Base.fst(193,18-193,42); use=FStar.FiniteSet.Base.fst(205,4-205,32)
                           (=
                            (FStar.FiniteSet.Base.remove_repeats
                             @x2
                             (FStar.FiniteSet.Base.set_as_list
                              @x2
                              (FStar.FiniteSet.Base.singleton @x2 @x3)))
                            (Prims.Cons U_zero @x2 @x3 (Prims.Nil U_zero @x2))))
                          ;; def=FStar.FiniteSet.Base.fst(202,39-202,68); use=FStar.FiniteSet.Base.fst(205,4-205,62)
                          (or
                           label_5
                           ;; def=FStar.FiniteSet.Base.fst(202,39-202,68); use=FStar.FiniteSet.Base.fst(205,4-205,62)
                           (=
                            (FStar.FiniteSet.Base.cardinality
                             @x2
                             (FStar.FiniteSet.Base.singleton @x2 @x3))
                            (BoxInt 1))))
                         :qid @query.8))))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(202,2-206,3)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Tm_arrow_ee52f1daa46926b815cefa75636f8f67)
             ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(202,2-206,3)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Tm_refine_ba78b4c3799eae649a45df6190fd5fcb)
                ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(202,2-206,3)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 Tm_refine_ba78b4c3799eae649a45df6190fd5fcb)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(202,2-206,3)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(202,2-206,3)
                    (ApplyTT @x1 @x4)))
                  :qid @query.11)))
               :qid @query.10)))
            :qid @query.9))))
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

; QUERY ID: (FStar.FiniteSet.Base.singleton_cardinality_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.insert_fact (Dummy_sort) Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Tm_abs_25387e48948dfea511a0a1db4d011337 () Term)
(declare-fun Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d (Term) Term)
(declare-fun Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20 (Term Term) Term)
(declare-fun Tm_abs_f2860f7cc02f9ba5be13a45e098182d1 (Term Term Term) Term)
; Equation for FStar.FiniteSet.Base.insert_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
     (FStar.FiniteSet.Base.insert_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_25387e48948dfea511a0a1db4d011337))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
      (FStar.FiniteSet.Base.insert_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.insert_fact))
  :named defn_equation_FStar.FiniteSet.Base.insert_fact))
; Equation for FStar.FiniteSet.Base.insert_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
      (FStar.FiniteSet.Base.insert_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(206,2-207,45); use=FStar.FiniteSet.Base.fsti(206,2-207,45)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 @x1)
         (HasType @x4 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(207,4-207,45); use=FStar.FiniteSet.Base.fsti(207,4-207,45)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(207,4-207,22); use=FStar.FiniteSet.Base.fsti(207,4-207,22)
         (BoxBool_proj_0
          (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.insert @x1 @x3 @x2)))
         ;; def=FStar.FiniteSet.Base.fsti(207,28-207,45); use=FStar.FiniteSet.Base.fsti(207,28-207,45)
         (or
          ;; def=FStar.FiniteSet.Base.fsti(207,28-207,34); use=FStar.FiniteSet.Base.fsti(207,28-207,34)
          (= @x4 @x3)
          ;; def=FStar.FiniteSet.Base.fsti(207,38-207,45); use=FStar.FiniteSet.Base.fsti(207,38-207,45)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2)))))
       :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.insert @x1 @x3 @x2)))
       :qid equation_FStar.FiniteSet.Base.insert_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
      (FStar.FiniteSet.Base.insert_fact @u0))
    :qid equation_FStar.FiniteSet.Base.insert_fact))
  :named equation_FStar.FiniteSet.Base.insert_fact))
; interpretation_Tm_abs_25387e48948dfea511a0a1db4d011337
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,21-207,45); use=FStar.FiniteSet.Base.fsti(206,21-207,45)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_25387e48948dfea511a0a1db4d011337 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d @x0)))
    :pattern ((ApplyTT Tm_abs_25387e48948dfea511a0a1db4d011337 @x0))
    :qid interpretation_Tm_abs_25387e48948dfea511a0a1db4d011337))
  :named interpretation_Tm_abs_25387e48948dfea511a0a1db4d011337))
; interpretation_Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,32-207,45); use=FStar.FiniteSet.Base.fsti(206,32-207,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d @x1) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d @x1) @x0))
    :qid interpretation_Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d))
  :named interpretation_Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d))
; interpretation_Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,39-207,45); use=FStar.FiniteSet.Base.fsti(206,39-207,45)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20 @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_f2860f7cc02f9ba5be13a45e098182d1 @x1 @x0 @x2)))
    :pattern ((ApplyTT (Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20))
  :named interpretation_Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20))
; interpretation_Tm_abs_f2860f7cc02f9ba5be13a45e098182d1
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,39-207,45); use=FStar.FiniteSet.Base.fsti(206,39-207,45)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f2860f7cc02f9ba5be13a45e098182d1 @x1 @x2 @x3) @x0)
     (Prims.l_iff
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.insert @x1 @x2 @x3)))
      (Prims.l_or (Prims.eq2 U_zero @x1 @x0 @x2) (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x3)))))
    :pattern ((ApplyTT (Tm_abs_f2860f7cc02f9ba5be13a45e098182d1 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f2860f7cc02f9ba5be13a45e098182d1))
  :named interpretation_Tm_abs_f2860f7cc02f9ba5be13a45e098182d1))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_25387e48948dfea511a0a1db4d011337))
   ;; def=FStar.FiniteSet.Base.fsti(206,2-207,45); use=FStar.FiniteSet.Base.fsti(206,2-207,45)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(207,4-207,45); use=FStar.FiniteSet.Base.fsti(207,4-207,45)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(207,4-207,22); use=FStar.FiniteSet.Base.fsti(207,4-207,22)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.insert @x0 @x2 @x1)))
       ;; def=FStar.FiniteSet.Base.fsti(207,28-207,45); use=FStar.FiniteSet.Base.fsti(207,28-207,45)
       (or
        ;; def=FStar.FiniteSet.Base.fsti(207,28-207,34); use=FStar.FiniteSet.Base.fsti(207,28-207,34)
        (= @x3 @x2)
        ;; def=FStar.FiniteSet.Base.fsti(207,38-207,45); use=FStar.FiniteSet.Base.fsti(207,38-207,45)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))))
     :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.insert @x0 @x2 @x1)))
     :qid l_quant_interp_d53fc26901fa031d2d82e46853c4cc0c)))
  :named l_quant_interp_d53fc26901fa031d2d82e46853c4cc0c))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_fact))
  :named typing_FStar.FiniteSet.Base.insert_fact))
; free var typing
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! ;; def=Prims.fst(181,11-181,15); use=Prims.fst(181,11-181,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
     (HasType (Prims.l_or @x0 @x1) Prims.prop))
    :pattern ((Prims.l_or @x0 @x1))
    :qid typing_Prims.l_or))
  :named typing_Prims.l_or))
; typing_Tm_abs_25387e48948dfea511a0a1db4d011337
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_25387e48948dfea511a0a1db4d011337 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_25387e48948dfea511a0a1db4d011337))
; typing_Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,32-207,45); use=FStar.FiniteSet.Base.fsti(206,32-207,45)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d @x0))
    :qid typing_Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d))
  :named typing_Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d))
; typing_Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,39-207,45); use=FStar.FiniteSet.Base.fsti(206,39-207,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20 @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20 @x0 @x1))
    :qid typing_Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20))
  :named typing_Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20))
; typing_Tm_abs_f2860f7cc02f9ba5be13a45e098182d1
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,39-207,45); use=FStar.FiniteSet.Base.fsti(206,39-207,45)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f2860f7cc02f9ba5be13a45e098182d1 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_f2860f7cc02f9ba5be13a45e098182d1 @x0 @x1 @x2))
    :qid typing_Tm_abs_f2860f7cc02f9ba5be13a45e098182d1))
  :named typing_Tm_abs_f2860f7cc02f9ba5be13a45e098182d1))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.FiniteSet.Base.insert_fact ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let insert_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(210,2-210,4)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(209,8-209,21); use=FStar.FiniteSet.Base.fst(210,2-210,4)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(209,8-209,21); use=FStar.FiniteSet.Base.fst(210,2-210,4)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(209,8-209,21); use=FStar.FiniteSet.Base.fst(210,2-210,4)
                (FStar.FiniteSet.Base.insert_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(210,2-210,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(210,2-210,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(210,2-210,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(210,2-210,4)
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

; QUERY ID: (FStar.FiniteSet.Base.insert_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.insert_contains_argument_fact (Dummy_sort) Term)
(declare-fun Tm_abs_252b45a9bdba8de72410ffa8f147cf67 (Term) Term)
(declare-fun Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead () Term)
(declare-fun Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4 (Term Term) Term)
; Equation for FStar.FiniteSet.Base.insert_contains_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
     (FStar.FiniteSet.Base.insert_contains_argument_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
      (FStar.FiniteSet.Base.insert_contains_argument_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.insert_contains_argument_fact))
  :named defn_equation_FStar.FiniteSet.Base.insert_contains_argument_fact))
; Equation for FStar.FiniteSet.Base.insert_contains_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
      (FStar.FiniteSet.Base.insert_contains_argument_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(215,2-216,22); use=FStar.FiniteSet.Base.fsti(215,2-216,22)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(216,4-216,22); use=FStar.FiniteSet.Base.fsti(216,4-216,22)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x3 (FStar.FiniteSet.Base.insert @x1 @x3 @x2))))
       :pattern ((FStar.FiniteSet.Base.insert @x1 @x3 @x2))
       :qid equation_FStar.FiniteSet.Base.insert_contains_argument_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
      (FStar.FiniteSet.Base.insert_contains_argument_fact @u0))
    :qid equation_FStar.FiniteSet.Base.insert_contains_argument_fact))
  :named equation_FStar.FiniteSet.Base.insert_contains_argument_fact))
; interpretation_Tm_abs_252b45a9bdba8de72410ffa8f147cf67
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(215,32-216,22); use=FStar.FiniteSet.Base.fsti(215,32-216,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_252b45a9bdba8de72410ffa8f147cf67 @x1) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_252b45a9bdba8de72410ffa8f147cf67 @x1) @x0))
    :qid interpretation_Tm_abs_252b45a9bdba8de72410ffa8f147cf67))
  :named interpretation_Tm_abs_252b45a9bdba8de72410ffa8f147cf67))
; interpretation_Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(215,21-216,22); use=FStar.FiniteSet.Base.fsti(215,21-216,22)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_252b45a9bdba8de72410ffa8f147cf67 @x0)))
    :pattern ((ApplyTT Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead @x0))
    :qid interpretation_Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead))
  :named interpretation_Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead))
; interpretation_Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(215,32-216,22); use=FStar.FiniteSet.Base.fsti(215,32-216,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4 @x1 @x2) @x0)
     (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.insert @x1 @x0 @x2))))
    :pattern ((ApplyTT (Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4))
  :named interpretation_Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead))
   ;; def=FStar.FiniteSet.Base.fsti(215,2-216,22); use=FStar.FiniteSet.Base.fsti(215,2-216,22)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.FiniteSet.Base.set @x0)) (HasType @x2 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(216,4-216,22); use=FStar.FiniteSet.Base.fsti(216,4-216,22)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 (FStar.FiniteSet.Base.insert @x0 @x2 @x1))))
     :pattern ((FStar.FiniteSet.Base.insert @x0 @x2 @x1))
     :qid l_quant_interp_0343cda32bd42dfcc8e17714b83f3717)))
  :named l_quant_interp_0343cda32bd42dfcc8e17714b83f3717))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_contains_argument_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_contains_argument_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_contains_argument_fact))
  :named typing_FStar.FiniteSet.Base.insert_contains_argument_fact))
; typing_Tm_abs_252b45a9bdba8de72410ffa8f147cf67
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(215,32-216,22); use=FStar.FiniteSet.Base.fsti(215,32-216,22)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_252b45a9bdba8de72410ffa8f147cf67 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_252b45a9bdba8de72410ffa8f147cf67 @x0))
    :qid typing_Tm_abs_252b45a9bdba8de72410ffa8f147cf67))
  :named typing_Tm_abs_252b45a9bdba8de72410ffa8f147cf67))
; typing_Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead))
; typing_Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(215,32-216,22); use=FStar.FiniteSet.Base.fsti(215,32-216,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4 @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4 @x0 @x1))
    :qid typing_Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4))
  :named typing_Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.insert_contains_argument_fact ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let insert_contains_argument_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(214,2-214,4)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(213,8-213,39); use=FStar.FiniteSet.Base.fst(214,2-214,4)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(213,8-213,39); use=FStar.FiniteSet.Base.fst(214,2-214,4)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(213,8-213,39); use=FStar.FiniteSet.Base.fst(214,2-214,4)
                (FStar.FiniteSet.Base.insert_contains_argument_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(214,2-214,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(214,2-214,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(214,2-214,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(214,2-214,4)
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

; QUERY ID: (FStar.FiniteSet.Base.insert_contains_argument_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.insert_contains_fact (Dummy_sort) Term)
(declare-fun Tm_abs_6af39219f8d68f92df1c9e7bdfadadef (Term) Term)
(declare-fun Tm_abs_8c4f78e2e8773710c8a7500879581899 (Term Term Term) Term)
(declare-fun Tm_abs_c9780d93eeaff81cc902531fa39f68eb (Term Term) Term)
(declare-fun Tm_abs_f4379628b4e198c8b212959e7974b1e7 () Term)
; Equation for FStar.FiniteSet.Base.insert_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
     (FStar.FiniteSet.Base.insert_contains_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_f4379628b4e198c8b212959e7974b1e7))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
      (FStar.FiniteSet.Base.insert_contains_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.insert_contains_fact))
  :named defn_equation_FStar.FiniteSet.Base.insert_contains_fact))
; Equation for FStar.FiniteSet.Base.insert_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
      (FStar.FiniteSet.Base.insert_contains_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(224,2-225,34); use=FStar.FiniteSet.Base.fsti(224,2-225,34)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         ;; def=FStar.FiniteSet.Base.fsti(225,4-225,11); use=FStar.FiniteSet.Base.fsti(225,4-225,11)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2)))
        ;; def=FStar.FiniteSet.Base.fsti(225,16-225,34); use=FStar.FiniteSet.Base.fsti(225,16-225,34)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.insert @x1 @x3 @x2))))
       :pattern ((FStar.FiniteSet.Base.insert @x1 @x3 @x2) (FStar.FiniteSet.Base.mem @x1 @x4 @x2))
       :qid equation_FStar.FiniteSet.Base.insert_contains_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
      (FStar.FiniteSet.Base.insert_contains_fact @u0))
    :qid equation_FStar.FiniteSet.Base.insert_contains_fact))
  :named equation_FStar.FiniteSet.Base.insert_contains_fact))
; interpretation_Tm_abs_6af39219f8d68f92df1c9e7bdfadadef
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,32-225,34); use=FStar.FiniteSet.Base.fsti(224,32-225,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_6af39219f8d68f92df1c9e7bdfadadef @x1) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_c9780d93eeaff81cc902531fa39f68eb @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_6af39219f8d68f92df1c9e7bdfadadef @x1) @x0))
    :qid interpretation_Tm_abs_6af39219f8d68f92df1c9e7bdfadadef))
  :named interpretation_Tm_abs_6af39219f8d68f92df1c9e7bdfadadef))
; interpretation_Tm_abs_8c4f78e2e8773710c8a7500879581899
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,39-225,34); use=FStar.FiniteSet.Base.fsti(224,39-225,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_8c4f78e2e8773710c8a7500879581899 @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.insert @x1 @x3 @x2)))))
    :pattern ((ApplyTT (Tm_abs_8c4f78e2e8773710c8a7500879581899 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_8c4f78e2e8773710c8a7500879581899))
  :named interpretation_Tm_abs_8c4f78e2e8773710c8a7500879581899))
; interpretation_Tm_abs_c9780d93eeaff81cc902531fa39f68eb
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,39-225,34); use=FStar.FiniteSet.Base.fsti(224,39-225,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_c9780d93eeaff81cc902531fa39f68eb @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_8c4f78e2e8773710c8a7500879581899 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_c9780d93eeaff81cc902531fa39f68eb @x1 @x2) @x0))
    :qid interpretation_Tm_abs_c9780d93eeaff81cc902531fa39f68eb))
  :named interpretation_Tm_abs_c9780d93eeaff81cc902531fa39f68eb))
; interpretation_Tm_abs_f4379628b4e198c8b212959e7974b1e7
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,21-225,34); use=FStar.FiniteSet.Base.fsti(224,21-225,34)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_f4379628b4e198c8b212959e7974b1e7 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_6af39219f8d68f92df1c9e7bdfadadef @x0)))
    :pattern ((ApplyTT Tm_abs_f4379628b4e198c8b212959e7974b1e7 @x0))
    :qid interpretation_Tm_abs_f4379628b4e198c8b212959e7974b1e7))
  :named interpretation_Tm_abs_f4379628b4e198c8b212959e7974b1e7))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_f4379628b4e198c8b212959e7974b1e7))
   ;; def=FStar.FiniteSet.Base.fsti(224,2-225,34); use=FStar.FiniteSet.Base.fsti(224,2-225,34)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       ;; def=FStar.FiniteSet.Base.fsti(225,4-225,11); use=FStar.FiniteSet.Base.fsti(225,4-225,11)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
      ;; def=FStar.FiniteSet.Base.fsti(225,16-225,34); use=FStar.FiniteSet.Base.fsti(225,16-225,34)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.insert @x0 @x2 @x1))))
     :pattern ((FStar.FiniteSet.Base.insert @x0 @x2 @x1) (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
     :qid l_quant_interp_c0b478898765393731c7d79e4d5017c0)))
  :named l_quant_interp_c0b478898765393731c7d79e4d5017c0))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_contains_fact))
  :named typing_FStar.FiniteSet.Base.insert_contains_fact))
; typing_Tm_abs_6af39219f8d68f92df1c9e7bdfadadef
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,32-225,34); use=FStar.FiniteSet.Base.fsti(224,32-225,34)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_6af39219f8d68f92df1c9e7bdfadadef @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_6af39219f8d68f92df1c9e7bdfadadef @x0))
    :qid typing_Tm_abs_6af39219f8d68f92df1c9e7bdfadadef))
  :named typing_Tm_abs_6af39219f8d68f92df1c9e7bdfadadef))
; typing_Tm_abs_8c4f78e2e8773710c8a7500879581899
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,39-225,34); use=FStar.FiniteSet.Base.fsti(224,39-225,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_8c4f78e2e8773710c8a7500879581899 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_8c4f78e2e8773710c8a7500879581899 @x0 @x1 @x2))
    :qid typing_Tm_abs_8c4f78e2e8773710c8a7500879581899))
  :named typing_Tm_abs_8c4f78e2e8773710c8a7500879581899))
; typing_Tm_abs_c9780d93eeaff81cc902531fa39f68eb
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,39-225,34); use=FStar.FiniteSet.Base.fsti(224,39-225,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_c9780d93eeaff81cc902531fa39f68eb @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_c9780d93eeaff81cc902531fa39f68eb @x0 @x1))
    :qid typing_Tm_abs_c9780d93eeaff81cc902531fa39f68eb))
  :named typing_Tm_abs_c9780d93eeaff81cc902531fa39f68eb))
; typing_Tm_abs_f4379628b4e198c8b212959e7974b1e7
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_f4379628b4e198c8b212959e7974b1e7 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_f4379628b4e198c8b212959e7974b1e7))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.FiniteSet.Base.insert_contains_fact ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let insert_contains_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(218,2-218,4)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(217,8-217,30); use=FStar.FiniteSet.Base.fst(218,2-218,4)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(217,8-217,30); use=FStar.FiniteSet.Base.fst(218,2-218,4)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(217,8-217,30); use=FStar.FiniteSet.Base.fst(218,2-218,4)
                (FStar.FiniteSet.Base.insert_contains_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(218,2-218,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(218,2-218,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(218,2-218,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(218,2-218,4)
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

; QUERY ID: (FStar.FiniteSet.Base.insert_contains_lemma, 1)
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
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; x : a (a)
(declare-fun x_157b99e815dc43d99415725267e9c452_1 () Term)
; binder_x_157b99e815dc43d99415725267e9c452_1
;;; Fact-ids: 
(assert
 (! (HasType x_157b99e815dc43d99415725267e9c452_1 x_9cd1733a5204f989dbb2f01d5984df93_0)
  :named binder_x_157b99e815dc43d99415725267e9c452_1))
; xs : xs: Prims.list a {FStar.List.Tot.Base.mem x xs /\ FStar.FiniteSet.Base.list_nonrepeating xs} (xs: Prims.list a {FStar.List.Tot.Base.mem x xs /\ FStar.FiniteSet.Base.list_nonrepeating xs})
(declare-fun x_548040682ca0052bcc7d3eab6f63ef14_2 () Term)
(declare-fun Tm_refine_2a28827a242e6de6af9cd1c176cc6d27 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_2a28827a242e6de6af9cd1c176cc6d27 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_2a28827a242e6de6af9cd1c176cc6d27))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,58-220,108); use=FStar.FiniteSet.Base.fst(220,58-220,108)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_2a28827a242e6de6af9cd1c176cc6d27)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(220,70-220,82); use=FStar.FiniteSet.Base.fst(220,70-220,82)
      (BoxBool_proj_0
       (FStar.List.Tot.Base.mem
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_157b99e815dc43d99415725267e9c452_1
        @x1))
      ;; def=FStar.FiniteSet.Base.fst(220,86-220,106); use=FStar.FiniteSet.Base.fst(220,86-220,106)
      (BoxBool_proj_0
       (FStar.FiniteSet.Base.list_nonrepeating x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_2a28827a242e6de6af9cd1c176cc6d27))
    :qid refinement_interpretation_Tm_refine_2a28827a242e6de6af9cd1c176cc6d27))
  :named refinement_interpretation_Tm_refine_2a28827a242e6de6af9cd1c176cc6d27))
; haseq for Tm_refine_2a28827a242e6de6af9cd1c176cc6d27
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_2a28827a242e6de6af9cd1c176cc6d27))
   (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_2a28827a242e6de6af9cd1c176cc6d27))
; binder_x_548040682ca0052bcc7d3eab6f63ef14_2
;;; Fact-ids: 
(assert
 (! (HasType x_548040682ca0052bcc7d3eab6f63ef14_2 Tm_refine_2a28827a242e6de6af9cd1c176cc6d27)
  :named binder_x_548040682ca0052bcc7d3eab6f63ef14_2))
(declare-fun Tm_refine_d73d3c6dac698306708d36ad2e6c1516 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,40-225,81); use=FStar.FiniteSet.Base.fst(220,40-225,81)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_d73d3c6dac698306708d36ad2e6c1516 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d73d3c6dac698306708d36ad2e6c1516 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d73d3c6dac698306708d36ad2e6c1516))
  :named refinement_kinding_Tm_refine_d73d3c6dac698306708d36ad2e6c1516))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,40-225,81); use=FStar.FiniteSet.Base.fst(220,40-225,81)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d73d3c6dac698306708d36ad2e6c1516 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(220,70-220,82); use=FStar.FiniteSet.Base.fst(220,70-220,82)
      (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x3 @x1))
      ;; def=FStar.FiniteSet.Base.fst(220,86-220,106); use=FStar.FiniteSet.Base.fst(220,86-220,106)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.list_nonrepeating @x2 @x1))
      ;; def=FStar.FiniteSet.Base.fst(220,40-225,81); use=FStar.FiniteSet.Base.fst(220,40-225,81)
      ;; def=FStar.FiniteSet.Base.fst(220,40-225,81); use=FStar.FiniteSet.Base.fst(220,40-225,81)
      (or
       ;; def=FStar.FiniteSet.Base.fst(224,2-225,81); use=FStar.FiniteSet.Base.fst(224,2-225,81)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(224,2-225,81); use=FStar.FiniteSet.Base.fst(224,2-225,81)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.FiniteSet.Base.fst(220,40-225,81); use=FStar.FiniteSet.Base.fst(220,40-225,81)
       (and
        ;; def=FStar.FiniteSet.Base.fst(220,40-220,41); use=FStar.FiniteSet.Base.fst(220,40-220,41)
        (Valid
         ;; def=FStar.FiniteSet.Base.fst(220,40-220,41); use=FStar.FiniteSet.Base.fst(220,40-220,41)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.FiniteSet.Base.fst(220,52-225,81); use=FStar.FiniteSet.Base.fst(220,52-225,81)
        (or
         ;; def=FStar.FiniteSet.Base.fst(224,2-225,81); use=FStar.FiniteSet.Base.fst(224,2-225,81)
         (Valid
          ;; def=FStar.FiniteSet.Base.fst(224,2-225,81); use=FStar.FiniteSet.Base.fst(224,2-225,81)
          (Prims.precedes
           U_zero
           U_zero
           @x2
           x_9cd1733a5204f989dbb2f01d5984df93_0
           @x3
           x_157b99e815dc43d99415725267e9c452_1))
         ;; def=FStar.FiniteSet.Base.fst(220,52-225,81); use=FStar.FiniteSet.Base.fst(220,52-225,81)
         (and
          ;; def=FStar.FiniteSet.Base.fst(220,52-220,53); use=FStar.FiniteSet.Base.fst(220,52-220,53)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(220,52-220,53); use=FStar.FiniteSet.Base.fst(220,52-220,53)
           (Prims.op_Equals_Equals_Equals
            U_zero
            @x2
            x_9cd1733a5204f989dbb2f01d5984df93_0
            @x3
            x_157b99e815dc43d99415725267e9c452_1))
          ;; def=FStar.FiniteSet.Base.fst(224,2-225,81); use=FStar.FiniteSet.Base.fst(224,2-225,81)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(224,2-225,81); use=FStar.FiniteSet.Base.fst(224,2-225,81)
           (Prims.precedes
            U_zero
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x1
            x_548040682ca0052bcc7d3eab6f63ef14_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d73d3c6dac698306708d36ad2e6c1516 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_d73d3c6dac698306708d36ad2e6c1516))
  :named refinement_interpretation_Tm_refine_d73d3c6dac698306708d36ad2e6c1516))
; haseq for Tm_refine_d73d3c6dac698306708d36ad2e6c1516
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,40-225,81); use=FStar.FiniteSet.Base.fst(220,40-225,81)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d73d3c6dac698306708d36ad2e6c1516 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d73d3c6dac698306708d36ad2e6c1516 @x0 @x1))))
    :qid haseqTm_refine_d73d3c6dac698306708d36ad2e6c1516))
  :named haseqTm_refine_d73d3c6dac698306708d36ad2e6c1516))
(declare-fun FStar.FiniteSet.Base.remove_from_nonrepeating_list (Term Term Term) Term)

(declare-fun Tm_refine_86e933fd893b07a9d31145adf95e557d (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(221,2-223,73)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_86e933fd893b07a9d31145adf95e557d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_86e933fd893b07a9d31145adf95e557d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_86e933fd893b07a9d31145adf95e557d))
  :named refinement_kinding_Tm_refine_86e933fd893b07a9d31145adf95e557d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(221,2-223,73)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_86e933fd893b07a9d31145adf95e557d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(221,17-221,38); use=FStar.FiniteSet.Base.fst(221,17-221,38)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.list_nonrepeating @x2 @x1))
      ;; def=FStar.FiniteSet.Base.fst(222,18-222,52); use=FStar.FiniteSet.Base.fst(222,18-222,52)
      (=
       (FStar.List.Tot.Base.length U_zero @x2 @x1)
       (Prims.op_Subtraction (FStar.List.Tot.Base.length U_zero @x2 @x3) (BoxInt 1)))
      ;; def=FStar.FiniteSet.Base.fst(223,18-223,71); use=FStar.FiniteSet.Base.fst(223,18-223,71)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=FStar.FiniteSet.Base.fst(223,29-223,70); use=FStar.FiniteSet.Base.fst(223,29-223,70)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(223,29-223,42); use=FStar.FiniteSet.Base.fst(223,29-223,42)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x1))
          ;; def=FStar.FiniteSet.Base.fst(223,48-223,70); use=FStar.FiniteSet.Base.fst(223,48-223,70)
          (and
           ;; def=FStar.FiniteSet.Base.fst(223,48-223,60); use=FStar.FiniteSet.Base.fst(223,48-223,60)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x3))
           ;; def=FStar.FiniteSet.Base.fst(223,64-223,70); use=FStar.FiniteSet.Base.fst(223,64-223,70)
           (not (= @x5 @x4)))))
        :qid refinement_interpretation_Tm_refine_86e933fd893b07a9d31145adf95e557d.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_86e933fd893b07a9d31145adf95e557d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_86e933fd893b07a9d31145adf95e557d))
  :named refinement_interpretation_Tm_refine_86e933fd893b07a9d31145adf95e557d))
; haseq for Tm_refine_86e933fd893b07a9d31145adf95e557d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(221,2-223,73)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_86e933fd893b07a9d31145adf95e557d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_86e933fd893b07a9d31145adf95e557d @x0 @x1 @x2))))
    :qid haseqTm_refine_86e933fd893b07a9d31145adf95e557d))
  :named haseqTm_refine_86e933fd893b07a9d31145adf95e557d))
; x: a ->     xs:       (xs: list a {FLT.mem x xs /\ list_nonrepeating xs})         {a << a \/ a === a /\ (x << x \/ x === x /\ xs << xs)}   -> xs':     list a       { list_nonrepeating xs' /\ FLT.length xs' = FLT.length xs - 1 /\         (forall (y: a). FLT.mem y xs' <==> FLT.mem y xs /\ y <> x) }
(declare-fun Tm_arrow_d33dfdd89d6483fd3f6627891f27636b () Term)
; kinding_Tm_arrow_d33dfdd89d6483fd3f6627891f27636b
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_d33dfdd89d6483fd3f6627891f27636b (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_d33dfdd89d6483fd3f6627891f27636b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,40-225,81); use=FStar.FiniteSet.Base.fst(220,40-225,81)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_d33dfdd89d6483fd3f6627891f27636b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_d33dfdd89d6483fd3f6627891f27636b))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_d33dfdd89d6483fd3f6627891f27636b))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_d33dfdd89d6483fd3f6627891f27636b))
; interpretation_Tm_arrow_d33dfdd89d6483fd3f6627891f27636b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,40-225,81); use=FStar.FiniteSet.Base.fst(220,40-225,81)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_d33dfdd89d6483fd3f6627891f27636b)
     (and
      ;; def=FStar.FiniteSet.Base.fst(220,40-225,81); use=FStar.FiniteSet.Base.fst(220,40-225,81)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 @x1)
          (HasType @x3 (Tm_refine_d73d3c6dac698306708d36ad2e6c1516 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_86e933fd893b07a9d31145adf95e557d @x1 @x3 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_d33dfdd89d6483fd3f6627891f27636b.1))
      (IsTotFun @x0)
      ;; def=FStar.FiniteSet.Base.fst(220,40-225,81); use=FStar.FiniteSet.Base.fst(220,40-225,81)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_d33dfdd89d6483fd3f6627891f27636b.2))
      ;; def=FStar.FiniteSet.Base.fst(220,40-225,81); use=FStar.FiniteSet.Base.fst(220,40-225,81)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_d33dfdd89d6483fd3f6627891f27636b.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_d33dfdd89d6483fd3f6627891f27636b))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_d33dfdd89d6483fd3f6627891f27636b))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_d33dfdd89d6483fd3f6627891f27636b))
(declare-fun FStar.FiniteSet.Base.remove_from_nonrepeating_list@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,8-220,37); use=FStar.FiniteSet.Base.fst(220,8-220,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.FiniteSet.Base.remove_from_nonrepeating_list@tok @x0) @x1) @x2)
     (FStar.FiniteSet.Base.remove_from_nonrepeating_list @x0 @x1 @x2))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT FStar.FiniteSet.Base.remove_from_nonrepeating_list@tok @x0) @x1)
       @x2))
    :qid token_correspondence_FStar.FiniteSet.Base.remove_from_nonrepeating_list))
  :named token_correspondence_FStar.FiniteSet.Base.remove_from_nonrepeating_list))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,8-220,37); use=FStar.FiniteSet.Base.fst(220,8-220,37)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       FStar.FiniteSet.Base.remove_from_nonrepeating_list@tok
       Tm_arrow_d33dfdd89d6483fd3f6627891f27636b))
     ;; def=FStar.FiniteSet.Base.fst(220,8-220,37); use=FStar.FiniteSet.Base.fst(220,8-220,37)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT
         (ApplyTT (ApplyTT FStar.FiniteSet.Base.remove_from_nonrepeating_list@tok @x1) @x2)
         @x3)
        (FStar.FiniteSet.Base.remove_from_nonrepeating_list @x1 @x2 @x3))
       :pattern ((FStar.FiniteSet.Base.remove_from_nonrepeating_list @x1 @x2 @x3))
       :qid function_token_typing_FStar.FiniteSet.Base.remove_from_nonrepeating_list.1)))
    :pattern ((ApplyTT @x0 FStar.FiniteSet.Base.remove_from_nonrepeating_list@tok))
    :qid function_token_typing_FStar.FiniteSet.Base.remove_from_nonrepeating_list))
  :named function_token_typing_FStar.FiniteSet.Base.remove_from_nonrepeating_list))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,8-220,37); use=FStar.FiniteSet.Base.fst(220,8-220,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (Tm_refine_d73d3c6dac698306708d36ad2e6c1516 @x0 @x1)))
     (HasType
      (FStar.FiniteSet.Base.remove_from_nonrepeating_list @x0 @x1 @x2)
      (Tm_refine_86e933fd893b07a9d31145adf95e557d @x0 @x2 @x1)))
    :pattern ((FStar.FiniteSet.Base.remove_from_nonrepeating_list @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.remove_from_nonrepeating_list))
  :named typing_FStar.FiniteSet.Base.remove_from_nonrepeating_list))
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
(declare-fun Tm_refine_9924a950c23f986bf364ecfa32a70ed0 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_9924a950c23f986bf364ecfa32a70ed0 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_9924a950c23f986bf364ecfa32a70ed0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(224,2-225,81)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_9924a950c23f986bf364ecfa32a70ed0)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(221,17-221,38); use=FStar.FiniteSet.Base.fst(224,2-225,81)
      (BoxBool_proj_0
       (FStar.FiniteSet.Base.list_nonrepeating x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))
      ;; def=FStar.FiniteSet.Base.fst(222,18-222,52); use=FStar.FiniteSet.Base.fst(224,2-225,81)
      (=
       (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)
       (Prims.op_Subtraction
        (FStar.List.Tot.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_548040682ca0052bcc7d3eab6f63ef14_2)
        (BoxInt 1)))
      ;; def=FStar.FiniteSet.Base.fst(223,18-223,71); use=FStar.FiniteSet.Base.fst(224,2-225,81)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.FiniteSet.Base.fst(223,29-223,70); use=FStar.FiniteSet.Base.fst(224,2-225,81)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(223,29-223,42); use=FStar.FiniteSet.Base.fst(224,2-225,81)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x1))
          ;; def=FStar.FiniteSet.Base.fst(223,48-223,70); use=FStar.FiniteSet.Base.fst(224,2-225,81)
          (and
           ;; def=FStar.FiniteSet.Base.fst(223,48-223,60); use=FStar.FiniteSet.Base.fst(224,2-225,81)
           (BoxBool_proj_0
            (FStar.List.Tot.Base.mem
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x2
             x_548040682ca0052bcc7d3eab6f63ef14_2))
           ;; def=FStar.FiniteSet.Base.fst(223,64-223,70); use=FStar.FiniteSet.Base.fst(224,2-225,81)
           (not (= @x2 x_157b99e815dc43d99415725267e9c452_1)))))
        :qid refinement_interpretation_Tm_refine_9924a950c23f986bf364ecfa32a70ed0.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_9924a950c23f986bf364ecfa32a70ed0))
    :qid refinement_interpretation_Tm_refine_9924a950c23f986bf364ecfa32a70ed0))
  :named refinement_interpretation_Tm_refine_9924a950c23f986bf364ecfa32a70ed0))
; haseq for Tm_refine_9924a950c23f986bf364ecfa32a70ed0
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_9924a950c23f986bf364ecfa32a70ed0))
   (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_9924a950c23f986bf364ecfa32a70ed0))
(declare-fun Tm_refine_ff8b62885c328f47f844cf9149edf9e9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(224,2-225,81)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ff8b62885c328f47f844cf9149edf9e9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ff8b62885c328f47f844cf9149edf9e9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ff8b62885c328f47f844cf9149edf9e9))
  :named refinement_kinding_Tm_refine_ff8b62885c328f47f844cf9149edf9e9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(224,2-225,81)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ff8b62885c328f47f844cf9149edf9e9 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(221,17-221,38); use=FStar.FiniteSet.Base.fst(224,2-225,81)
      (BoxBool_proj_0
       (FStar.FiniteSet.Base.list_nonrepeating x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))
      ;; def=FStar.FiniteSet.Base.fst(222,18-222,52); use=FStar.FiniteSet.Base.fst(224,2-225,81)
      (=
       (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)
       (Prims.op_Subtraction
        (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2)
        (BoxInt 1)))
      ;; def=FStar.FiniteSet.Base.fst(223,18-223,71); use=FStar.FiniteSet.Base.fst(224,2-225,81)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.FiniteSet.Base.fst(223,29-223,70); use=FStar.FiniteSet.Base.fst(224,2-225,81)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(223,29-223,42); use=FStar.FiniteSet.Base.fst(224,2-225,81)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x1))
          ;; def=FStar.FiniteSet.Base.fst(223,48-223,70); use=FStar.FiniteSet.Base.fst(224,2-225,81)
          (and
           ;; def=FStar.FiniteSet.Base.fst(223,48-223,60); use=FStar.FiniteSet.Base.fst(224,2-225,81)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x2))
           ;; def=FStar.FiniteSet.Base.fst(223,64-223,70); use=FStar.FiniteSet.Base.fst(224,2-225,81)
           (not (= @x3 x_157b99e815dc43d99415725267e9c452_1)))))
        :qid refinement_interpretation_Tm_refine_ff8b62885c328f47f844cf9149edf9e9.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ff8b62885c328f47f844cf9149edf9e9 @x2)))
    :qid refinement_interpretation_Tm_refine_ff8b62885c328f47f844cf9149edf9e9))
  :named refinement_interpretation_Tm_refine_ff8b62885c328f47f844cf9149edf9e9))
; haseq for Tm_refine_ff8b62885c328f47f844cf9149edf9e9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(224,2-225,81)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ff8b62885c328f47f844cf9149edf9e9 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ff8b62885c328f47f844cf9149edf9e9 @x0))))
    :qid haseqTm_refine_ff8b62885c328f47f844cf9149edf9e9))
  :named haseqTm_refine_ff8b62885c328f47f844cf9149edf9e9))


; Encoding query formula : (~(Cons? xs) ==> Prims.l_False) /\
; (forall (b: a) (b: Prims.list a).
;     xs == b :: b ==>
;     (forall (k:
;         Prims.pure_post (xs':
;             Prims.list a
;               { FStar.FiniteSet.Base.list_nonrepeating xs' /\
;                 FStar.List.Tot.Base.length xs' = FStar.List.Tot.Base.length xs - 1 /\
;                 (forall (y: a).
;                     FStar.List.Tot.Base.mem y xs' <==> FStar.List.Tot.Base.mem y xs /\ y <> x) })).
;         (forall (x:
;             xs':
;             Prims.list a
;               { FStar.FiniteSet.Base.list_nonrepeating xs' /\
;                 FStar.List.Tot.Base.length xs' = FStar.List.Tot.Base.length xs - 1 /\
;                 (forall (y: a).
;                     FStar.List.Tot.Base.mem y xs' <==> FStar.List.Tot.Base.mem y xs /\ y <> x) }).
;             {:pattern Prims.guard_free (k x)}
;             k x) ==>
;         (x = b == true ==>
;           FStar.FiniteSet.Base.list_nonrepeating b /\
;           FStar.List.Tot.Base.length b = FStar.List.Tot.Base.length xs - 1 /\
;           (forall (y: a). FStar.List.Tot.Base.mem y b <==> FStar.List.Tot.Base.mem y xs /\ y <> x)) /\
;         (~(x = b = true) ==>
;           (forall (b: Prims.bool).
;               x = b == b ==>
;               FStar.List.Tot.Base.mem x b /\ FStar.FiniteSet.Base.list_nonrepeating b /\
;               (a << a \/ (x << x \/ b << xs)) /\
;               (forall (any_result: Prims.list a).
;                   b == any_result ==>
;                   (forall (any_result:
;                       xs':
;                       Prims.list a
;                         { FStar.FiniteSet.Base.list_nonrepeating xs' /\
;                           FStar.List.Tot.Base.length xs' = FStar.List.Tot.Base.length b - 1 /\
;                           (forall (y: a).
;                               FStar.List.Tot.Base.mem y xs' <==>
;                               FStar.List.Tot.Base.mem y b /\ y <> x) }).
;                       FStar.FiniteSet.Base.remove_from_nonrepeating_list x b == any_result ==>
;                       (forall (return_val:
;                           xs':
;                           Prims.list a
;                             { FStar.FiniteSet.Base.list_nonrepeating xs' /\
;                               FStar.List.Tot.Base.length xs' = FStar.List.Tot.Base.length b - 1 /\
;                               (forall (y: a).
;                                   FStar.List.Tot.Base.mem y xs' <==>
;                                   FStar.List.Tot.Base.mem y b /\ y <> x) }).
;                           return_val == FStar.FiniteSet.Base.remove_from_nonrepeating_list x b ==>
;                           FStar.FiniteSet.Base.remove_from_nonrepeating_list x b == return_val ==>
;                           (forall (any_result: Prims.list a).
;                               b :: FStar.FiniteSet.Base.remove_from_nonrepeating_list x b ==
;                               any_result ==>
;                               FStar.FiniteSet.Base.list_nonrepeating (b ::
;                                   FStar.FiniteSet.Base.remove_from_nonrepeating_list x b) /\
;                               FStar.List.Tot.Base.length (b ::
;                                   FStar.FiniteSet.Base.remove_from_nonrepeating_list x b) =
;                               FStar.List.Tot.Base.length xs - 1 /\
;                               (forall (y: a).
;                                   FStar.List.Tot.Base.mem y
;                                     (b :: FStar.FiniteSet.Base.remove_from_nonrepeating_list x b) <==>
;                                   FStar.List.Tot.Base.mem y xs /\ y <> x)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec remove_from_nonrepeating_list’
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
   ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(224,2-225,81)
   (and
    (implies
     ;; def=FStar.FiniteSet.Base.fst(220,59-220,61); use=FStar.FiniteSet.Base.fst(224,8-224,10)
     (not
      ;; def=FStar.FiniteSet.Base.fst(220,59-220,61); use=FStar.FiniteSet.Base.fst(224,8-224,10)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_548040682ca0052bcc7d3eab6f63ef14_2)))
     label_1)
    ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(224,2-225,81)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 x_9cd1733a5204f989dbb2f01d5984df93_0)
       ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(224,2-225,81)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
           ;; def=FStar.FiniteSet.Base.fst(220,59-225,12); use=FStar.FiniteSet.Base.fst(224,8-225,12)
           (=
            x_548040682ca0052bcc7d3eab6f63ef14_2
            (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x0 @x1)))
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Prims.pure_post U_zero Tm_refine_9924a950c23f986bf364ecfa32a70ed0))
              ;; def=Prims.fst(368,29-368,90); use=FStar.FiniteSet.Base.fst(224,2-225,81)
              (forall ((@x3 Term))
               (! ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(224,2-225,81)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(224,2-225,81)
                 (ApplyTT @x2 @x3))
                :pattern ((ApplyTT @x2 @x3))
                :qid @query.3)))
             ;; def=Prims.fst(355,2-355,39); use=FStar.FiniteSet.Base.fst(224,2-225,81)
             (and
              (implies
               ;; def=FStar.FiniteSet.Base.fst(225,19-225,25); use=FStar.FiniteSet.Base.fst(225,19-225,25)
               (=
                (Prims.op_Equality
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_157b99e815dc43d99415725267e9c452_1
                 @x0)
                (BoxBool true))
               ;; def=FStar.FiniteSet.Base.fst(221,17-223,71); use=FStar.FiniteSet.Base.fst(225,31-225,33)
               (and
                ;; def=FStar.FiniteSet.Base.fst(221,17-221,38); use=FStar.FiniteSet.Base.fst(225,31-225,33)
                (or
                 label_2
                 ;; def=FStar.FiniteSet.Base.fst(221,17-221,38); use=FStar.FiniteSet.Base.fst(225,31-225,33)
                 (BoxBool_proj_0
                  (FStar.FiniteSet.Base.list_nonrepeating x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)))
                ;; def=FStar.FiniteSet.Base.fst(222,18-222,52); use=FStar.FiniteSet.Base.fst(225,31-225,33)
                (or
                 label_3
                 ;; def=FStar.FiniteSet.Base.fst(222,18-222,52); use=FStar.FiniteSet.Base.fst(225,31-225,33)
                 (=
                  (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)
                  (Prims.op_Subtraction
                   (FStar.List.Tot.Base.length
                    U_zero
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    x_548040682ca0052bcc7d3eab6f63ef14_2)
                   (BoxInt 1))))
                ;; def=FStar.FiniteSet.Base.fst(223,18-223,71); use=FStar.FiniteSet.Base.fst(225,31-225,33)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
                   ;; def=FStar.FiniteSet.Base.fst(223,29-223,70); use=FStar.FiniteSet.Base.fst(225,31-225,33)
                   (or
                    label_4
                    ;; def=FStar.FiniteSet.Base.fst(223,29-223,70); use=FStar.FiniteSet.Base.fst(225,31-225,33)
                    (iff
                     ;; def=FStar.FiniteSet.Base.fst(223,29-223,42); use=FStar.FiniteSet.Base.fst(225,31-225,33)
                     (BoxBool_proj_0
                      (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x1))
                     ;; def=FStar.FiniteSet.Base.fst(223,48-223,70); use=FStar.FiniteSet.Base.fst(225,31-225,33)
                     (and
                      ;; def=FStar.FiniteSet.Base.fst(223,48-223,60); use=FStar.FiniteSet.Base.fst(225,31-225,33)
                      (BoxBool_proj_0
                       (FStar.List.Tot.Base.mem
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        @x3
                        x_548040682ca0052bcc7d3eab6f63ef14_2))
                      ;; def=FStar.FiniteSet.Base.fst(223,64-223,70); use=FStar.FiniteSet.Base.fst(225,31-225,33)
                      (not (= @x3 x_157b99e815dc43d99415725267e9c452_1))))))
                  :qid @query.4))))
              (implies
               ;; def=Prims.fst(355,19-355,21); use=FStar.FiniteSet.Base.fst(224,2-225,81)
               (not
                ;; def=FStar.FiniteSet.Base.fst(225,19-225,25); use=FStar.FiniteSet.Base.fst(225,19-225,25)
                (=
                 (Prims.op_Equality
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_157b99e815dc43d99415725267e9c452_1
                  @x0)
                 (BoxBool true)))
               ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(224,2-225,81)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 Prims.bool)
                   ;; def=FStar.FiniteSet.Base.fst(225,19-225,81); use=FStar.FiniteSet.Base.fst(225,19-225,81)
                   (=
                    (Prims.op_Equality
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_157b99e815dc43d99415725267e9c452_1
                     @x0)
                    @x3))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(224,2-225,81)
                  (and
                   ;; def=FStar.FiniteSet.Base.fst(220,70-220,82); use=FStar.FiniteSet.Base.fst(225,78-225,80)
                   (or
                    label_5
                    ;; def=FStar.FiniteSet.Base.fst(220,70-220,82); use=FStar.FiniteSet.Base.fst(225,78-225,80)
                    (BoxBool_proj_0
                     (FStar.List.Tot.Base.mem
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_157b99e815dc43d99415725267e9c452_1
                      @x1)))
                   ;; def=FStar.FiniteSet.Base.fst(220,86-220,106); use=FStar.FiniteSet.Base.fst(225,78-225,80)
                   (or
                    label_6
                    ;; def=FStar.FiniteSet.Base.fst(220,86-220,106); use=FStar.FiniteSet.Base.fst(225,78-225,80)
                    (BoxBool_proj_0
                     (FStar.FiniteSet.Base.list_nonrepeating
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      @x1)))
                   ;; def=FStar.FiniteSet.Base.fst(220,40-225,81); use=FStar.FiniteSet.Base.fst(225,78-225,80)
                   (or
                    label_7
                    ;; def=FStar.FiniteSet.Base.fst(224,2-225,81); use=FStar.FiniteSet.Base.fst(225,78-225,80)
                    (Valid
                     ;; def=FStar.FiniteSet.Base.fst(224,2-225,81); use=FStar.FiniteSet.Base.fst(225,78-225,80)
                     (Prims.precedes
                      (U_succ U_zero)
                      (U_succ U_zero)
                      Prims.eqtype
                      Prims.eqtype
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_9cd1733a5204f989dbb2f01d5984df93_0))
                    ;; def=FStar.FiniteSet.Base.fst(224,2-225,81); use=FStar.FiniteSet.Base.fst(225,78-225,80)
                    (Valid
                     ;; def=FStar.FiniteSet.Base.fst(224,2-225,81); use=FStar.FiniteSet.Base.fst(225,78-225,80)
                     (Prims.precedes
                      U_zero
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_157b99e815dc43d99415725267e9c452_1
                      x_157b99e815dc43d99415725267e9c452_1))
                    ;; def=FStar.FiniteSet.Base.fst(224,2-225,81); use=FStar.FiniteSet.Base.fst(225,78-225,80)
                    (Valid
                     ;; def=FStar.FiniteSet.Base.fst(224,2-225,81); use=FStar.FiniteSet.Base.fst(225,78-225,80)
                     (Prims.precedes
                      U_zero
                      U_zero
                      (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                      (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                      @x1
                      x_548040682ca0052bcc7d3eab6f63ef14_2)))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(224,2-225,81)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                       ;; def=FStar.FiniteSet.Base.fst(220,59-225,12); use=FStar.FiniteSet.Base.fst(224,2-225,81)
                       (= @x1 @x4))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(224,2-225,81)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 (Tm_refine_ff8b62885c328f47f844cf9149edf9e9 @x1))
                          ;; def=FStar.FiniteSet.Base.fst(221,2-225,81); use=FStar.FiniteSet.Base.fst(225,45-225,81)
                          (=
                           (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_157b99e815dc43d99415725267e9c452_1
                            @x1)
                           @x5))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.FiniteSet.Base.fst(224,2-225,81)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 (Tm_refine_ff8b62885c328f47f844cf9149edf9e9 @x1))
                             ;; def=Prims.fst(322,26-322,41); use=FStar.FiniteSet.Base.fst(224,2-225,81)
                             (=
                              @x6
                              (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_157b99e815dc43d99415725267e9c452_1
                               @x1))
                             ;; def=Prims.fst(578,20-578,22); use=FStar.FiniteSet.Base.fst(224,2-225,81)
                             (=
                              (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_157b99e815dc43d99415725267e9c452_1
                               @x1)
                              @x6))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(224,2-225,81)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x7
                                 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                                ;; def=FStar.FiniteSet.Base.fst(221,2-225,81); use=FStar.FiniteSet.Base.fst(224,2-225,81)
                                (=
                                 (Prims.Cons
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x0
                                  (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_157b99e815dc43d99415725267e9c452_1
                                   @x1))
                                 @x7))
                               ;; def=FStar.FiniteSet.Base.fst(221,17-223,71); use=FStar.FiniteSet.Base.fst(225,39-225,81)
                               (and
                                ;; def=FStar.FiniteSet.Base.fst(221,17-221,38); use=FStar.FiniteSet.Base.fst(225,39-225,81)
                                (or
                                 label_8
                                 ;; def=FStar.FiniteSet.Base.fst(221,17-221,38); use=FStar.FiniteSet.Base.fst(225,39-225,81)
                                 (BoxBool_proj_0
                                  (FStar.FiniteSet.Base.list_nonrepeating
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   (Prims.Cons
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x0
                                    (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_157b99e815dc43d99415725267e9c452_1
                                     @x1)))))
                                ;; def=FStar.FiniteSet.Base.fst(222,18-222,52); use=FStar.FiniteSet.Base.fst(225,39-225,81)
                                (or
                                 label_9
                                 ;; def=FStar.FiniteSet.Base.fst(222,18-222,52); use=FStar.FiniteSet.Base.fst(225,39-225,81)
                                 (=
                                  (FStar.List.Tot.Base.length
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   (Prims.Cons
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x0
                                    (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_157b99e815dc43d99415725267e9c452_1
                                     @x1)))
                                  (Prims.op_Subtraction
                                   (FStar.List.Tot.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_548040682ca0052bcc7d3eab6f63ef14_2)
                                   (BoxInt 1))))
                                ;; def=FStar.FiniteSet.Base.fst(223,18-223,71); use=FStar.FiniteSet.Base.fst(225,39-225,81)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (HasType @x8 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                   ;; def=FStar.FiniteSet.Base.fst(223,29-223,70); use=FStar.FiniteSet.Base.fst(225,39-225,81)
                                   (or
                                    label_10
                                    ;; def=FStar.FiniteSet.Base.fst(223,29-223,70); use=FStar.FiniteSet.Base.fst(225,39-225,81)
                                    (iff
                                     ;; def=FStar.FiniteSet.Base.fst(223,29-223,42); use=FStar.FiniteSet.Base.fst(225,39-225,81)
                                     (BoxBool_proj_0
                                      (FStar.List.Tot.Base.mem
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       @x8
                                       (Prims.Cons
                                        U_zero
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        @x0
                                        (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                         x_157b99e815dc43d99415725267e9c452_1
                                         @x1))))
                                     ;; def=FStar.FiniteSet.Base.fst(223,48-223,70); use=FStar.FiniteSet.Base.fst(225,39-225,81)
                                     (and
                                      ;; def=FStar.FiniteSet.Base.fst(223,48-223,60); use=FStar.FiniteSet.Base.fst(225,39-225,81)
                                      (BoxBool_proj_0
                                       (FStar.List.Tot.Base.mem
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        @x8
                                        x_548040682ca0052bcc7d3eab6f63ef14_2))
                                      ;; def=FStar.FiniteSet.Base.fst(223,64-223,70); use=FStar.FiniteSet.Base.fst(225,39-225,81)
                                      (not (= @x8 x_157b99e815dc43d99415725267e9c452_1))))))
                                  :qid @query.10))))
                              :qid @query.9)))
                           :qid @query.8)))
                        :qid @query.7)))
                     :qid @query.6))))
                 :qid @query.5)))))
            :qid @query.2)))
         :qid @query.1)))
      :qid @query))))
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

; QUERY ID: (FStar.FiniteSet.Base.remove_from_nonrepeating_list, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.remove_from_nonrepeating_list (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented
 (Fuel Term Term Term)
 Term)
(declare-fun Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1 (Term Term) Term)
(declare-fun Tm_refine_86e933fd893b07a9d31145adf95e557d (Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_from_nonrepeating_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,8-220,37); use=FStar.FiniteSet.Base.fst(220,8-220,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.remove_from_nonrepeating_list @x0 @x1 @x2)
     (FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.FiniteSet.Base.remove_from_nonrepeating_list @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented))
  :named @fuel_correspondence_FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_from_nonrepeating_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,8-220,37); use=FStar.FiniteSet.Base.fst(220,8-220,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern
     ((FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented))
  :named @fuel_irrelevance_FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.FiniteSet.Base.remove_from_nonrepeating_list
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_from_nonrepeating_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,8-220,37); use=FStar.FiniteSet.Base.fst(220,8-220,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 @x1)
      (HasType @x3 (Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1 @x1 @x2)))
     (=
      (FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Cons @lb4)
        (let ((@lb5 (Prims.op_Equality @x1 @x2 (Prims.Cons_@hd @lb4))))
         (ite
          (= @lb5 (BoxBool true))
          (Prims.Cons_@tl @lb4)
          (Prims.Cons
           U_zero
           @x1
           (Prims.Cons_@hd @lb4)
           (FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented
            @u0
            @x1
            @x2
            (Prims.Cons_@tl @lb4)))))
        Tm_unit))))
    :weight 0
    :pattern
     ((FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented))
  :named equation_with_fuel_FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented))
; haseq for Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_from_nonrepeating_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,58-220,108); use=FStar.FiniteSet.Base.fst(220,58-220,108)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1 @x0 @x1))))
    :qid haseqTm_refine_01ab3eff280b3cc0df0a98270f8cbce1))
  :named haseqTm_refine_01ab3eff280b3cc0df0a98270f8cbce1))
; haseq for Tm_refine_86e933fd893b07a9d31145adf95e557d
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_from_nonrepeating_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(221,2-223,73)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_86e933fd893b07a9d31145adf95e557d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_86e933fd893b07a9d31145adf95e557d @x0 @x1 @x2))))
    :qid haseqTm_refine_86e933fd893b07a9d31145adf95e557d))
  :named haseqTm_refine_86e933fd893b07a9d31145adf95e557d))
; refinement_interpretation
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_from_nonrepeating_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,58-220,108); use=FStar.FiniteSet.Base.fst(220,58-220,108)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(220,70-220,82); use=FStar.FiniteSet.Base.fst(220,70-220,82)
      (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x3 @x1))
      ;; def=FStar.FiniteSet.Base.fst(220,86-220,106); use=FStar.FiniteSet.Base.fst(220,86-220,106)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.list_nonrepeating @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1))
  :named refinement_interpretation_Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1))
; refinement_interpretation
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_from_nonrepeating_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(221,2-223,73)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_86e933fd893b07a9d31145adf95e557d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(221,17-221,38); use=FStar.FiniteSet.Base.fst(221,17-221,38)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.list_nonrepeating @x2 @x1))
      ;; def=FStar.FiniteSet.Base.fst(222,18-222,52); use=FStar.FiniteSet.Base.fst(222,18-222,52)
      (=
       (FStar.List.Tot.Base.length U_zero @x2 @x1)
       (Prims.op_Subtraction (FStar.List.Tot.Base.length U_zero @x2 @x3) (BoxInt 1)))
      ;; def=FStar.FiniteSet.Base.fst(223,18-223,71); use=FStar.FiniteSet.Base.fst(223,18-223,71)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=FStar.FiniteSet.Base.fst(223,29-223,70); use=FStar.FiniteSet.Base.fst(223,29-223,70)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(223,29-223,42); use=FStar.FiniteSet.Base.fst(223,29-223,42)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x1))
          ;; def=FStar.FiniteSet.Base.fst(223,48-223,70); use=FStar.FiniteSet.Base.fst(223,48-223,70)
          (and
           ;; def=FStar.FiniteSet.Base.fst(223,48-223,60); use=FStar.FiniteSet.Base.fst(223,48-223,60)
           (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x3))
           ;; def=FStar.FiniteSet.Base.fst(223,64-223,70); use=FStar.FiniteSet.Base.fst(223,64-223,70)
           (not (= @x5 @x4)))))
        :qid refinement_interpretation_Tm_refine_86e933fd893b07a9d31145adf95e557d.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_86e933fd893b07a9d31145adf95e557d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_86e933fd893b07a9d31145adf95e557d))
  :named refinement_interpretation_Tm_refine_86e933fd893b07a9d31145adf95e557d))
; refinement kinding
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_from_nonrepeating_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,58-220,108); use=FStar.FiniteSet.Base.fst(220,58-220,108)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1))
  :named refinement_kinding_Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1))
; refinement kinding
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_from_nonrepeating_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(221,2-223,73)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_86e933fd893b07a9d31145adf95e557d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_86e933fd893b07a9d31145adf95e557d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_86e933fd893b07a9d31145adf95e557d))
  :named refinement_kinding_Tm_refine_86e933fd893b07a9d31145adf95e557d))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_from_nonrepeating_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,8-220,37); use=FStar.FiniteSet.Base.fst(220,8-220,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 @x1)
      (HasType @x3 (Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1 @x1 @x2)))
     (HasType
      (FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented @u0 @x1 @x2 @x3)
      (Tm_refine_86e933fd893b07a9d31145adf95e557d @x1 @x3 @x2)))
    :pattern
     ((FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented))
  :named token_correspondence_FStar.FiniteSet.Base.remove_from_nonrepeating_list.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_from_nonrepeating_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(220,8-220,37); use=FStar.FiniteSet.Base.fst(220,8-220,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (Tm_refine_01ab3eff280b3cc0df0a98270f8cbce1 @x0 @x1)))
     (HasType
      (FStar.FiniteSet.Base.remove_from_nonrepeating_list @x0 @x1 @x2)
      (Tm_refine_86e933fd893b07a9d31145adf95e557d @x0 @x2 @x1)))
    :pattern ((FStar.FiniteSet.Base.remove_from_nonrepeating_list @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.remove_from_nonrepeating_list))
  :named typing_FStar.FiniteSet.Base.remove_from_nonrepeating_list))
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; s1 : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_1 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_1
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_1))
; s2 : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_2 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_2
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_2))
; Uninterpreted function symbol for impure function
(declare-fun
 FStar.FiniteSet.Base.nonrepeating_lists_with_same_elements_have_same_length
 (Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun FStar.FiniteSet.Base.nonrepeating_lists_with_same_elements_have_same_length@tok () Term)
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
(declare-fun Tm_refine_2b7858c63116956b31b1815f8d2494b4 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_2b7858c63116956b31b1815f8d2494b4 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_2b7858c63116956b31b1815f8d2494b4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(228,18-228,108); use=FStar.FiniteSet.Base.fst(230,2-232,111)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_2b7858c63116956b31b1815f8d2494b4)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(228,18-228,38); use=FStar.FiniteSet.Base.fst(230,2-232,111)
      (BoxBool_proj_0
       (FStar.FiniteSet.Base.list_nonrepeating
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_b7e5de572d8603e64ece0cd9fa03750b_1))
      ;; def=FStar.FiniteSet.Base.fst(228,42-228,62); use=FStar.FiniteSet.Base.fst(230,2-232,111)
      (BoxBool_proj_0
       (FStar.FiniteSet.Base.list_nonrepeating
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_b7e5de572d8603e64ece0cd9fa03750b_2))
      ;; def=FStar.FiniteSet.Base.fst(228,66-228,108); use=FStar.FiniteSet.Base.fst(230,2-232,111)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.FiniteSet.Base.fst(228,77-228,107); use=FStar.FiniteSet.Base.fst(230,2-232,111)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(228,77-228,89); use=FStar.FiniteSet.Base.fst(230,2-232,111)
          (BoxBool_proj_0
           (FStar.List.Tot.Base.mem
            x_9cd1733a5204f989dbb2f01d5984df93_0
            @x2
            x_b7e5de572d8603e64ece0cd9fa03750b_1))
          ;; def=FStar.FiniteSet.Base.fst(228,95-228,107); use=FStar.FiniteSet.Base.fst(230,2-232,111)
          (BoxBool_proj_0
           (FStar.List.Tot.Base.mem
            x_9cd1733a5204f989dbb2f01d5984df93_0
            @x2
            x_b7e5de572d8603e64ece0cd9fa03750b_2))))
        :qid refinement_interpretation_Tm_refine_2b7858c63116956b31b1815f8d2494b4.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_2b7858c63116956b31b1815f8d2494b4))
    :qid refinement_interpretation_Tm_refine_2b7858c63116956b31b1815f8d2494b4))
  :named refinement_interpretation_Tm_refine_2b7858c63116956b31b1815f8d2494b4))
; haseq for Tm_refine_2b7858c63116956b31b1815f8d2494b4
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_2b7858c63116956b31b1815f8d2494b4))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_2b7858c63116956b31b1815f8d2494b4))
(declare-fun Tm_refine_a476e436fb94ba146c81414d79ef0e1e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(230,2-232,111)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a476e436fb94ba146c81414d79ef0e1e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a476e436fb94ba146c81414d79ef0e1e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a476e436fb94ba146c81414d79ef0e1e))
  :named refinement_kinding_Tm_refine_a476e436fb94ba146c81414d79ef0e1e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(230,2-232,111)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a476e436fb94ba146c81414d79ef0e1e @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(221,17-221,38); use=FStar.FiniteSet.Base.fst(230,2-232,111)
      (BoxBool_proj_0
       (FStar.FiniteSet.Base.list_nonrepeating x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))
      ;; def=FStar.FiniteSet.Base.fst(222,18-222,52); use=FStar.FiniteSet.Base.fst(230,2-232,111)
      (=
       (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)
       (Prims.op_Subtraction
        (FStar.List.Tot.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_b7e5de572d8603e64ece0cd9fa03750b_2)
        (BoxInt 1)))
      ;; def=FStar.FiniteSet.Base.fst(223,18-223,71); use=FStar.FiniteSet.Base.fst(230,2-232,111)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.FiniteSet.Base.fst(223,29-223,70); use=FStar.FiniteSet.Base.fst(230,2-232,111)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(223,29-223,42); use=FStar.FiniteSet.Base.fst(230,2-232,111)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x1))
          ;; def=FStar.FiniteSet.Base.fst(223,48-223,70); use=FStar.FiniteSet.Base.fst(230,2-232,111)
          (and
           ;; def=FStar.FiniteSet.Base.fst(223,48-223,60); use=FStar.FiniteSet.Base.fst(230,2-232,111)
           (BoxBool_proj_0
            (FStar.List.Tot.Base.mem
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x3
             x_b7e5de572d8603e64ece0cd9fa03750b_2))
           ;; def=FStar.FiniteSet.Base.fst(223,64-223,70); use=FStar.FiniteSet.Base.fst(230,2-232,111)
           (not (= @x3 @x2)))))
        :qid refinement_interpretation_Tm_refine_a476e436fb94ba146c81414d79ef0e1e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a476e436fb94ba146c81414d79ef0e1e @x2)))
    :qid refinement_interpretation_Tm_refine_a476e436fb94ba146c81414d79ef0e1e))
  :named refinement_interpretation_Tm_refine_a476e436fb94ba146c81414d79ef0e1e))
; haseq for Tm_refine_a476e436fb94ba146c81414d79ef0e1e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(230,2-232,111)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a476e436fb94ba146c81414d79ef0e1e @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a476e436fb94ba146c81414d79ef0e1e @x0))))
    :qid haseqTm_refine_a476e436fb94ba146c81414d79ef0e1e))
  :named haseqTm_refine_a476e436fb94ba146c81414d79ef0e1e))
(declare-fun Tm_refine_da7613c4b759a67301f33c0ad4135aaf (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(227,65-232,111); use=FStar.FiniteSet.Base.fst(232,16-232,70)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_da7613c4b759a67301f33c0ad4135aaf @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_da7613c4b759a67301f33c0ad4135aaf @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_da7613c4b759a67301f33c0ad4135aaf))
  :named refinement_kinding_Tm_refine_da7613c4b759a67301f33c0ad4135aaf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(227,65-232,111); use=FStar.FiniteSet.Base.fst(232,16-232,70)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_da7613c4b759a67301f33c0ad4135aaf @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(227,65-232,111); use=FStar.FiniteSet.Base.fst(232,16-232,70)
      ;; def=FStar.FiniteSet.Base.fst(227,65-232,111); use=FStar.FiniteSet.Base.fst(232,16-232,70)
      (or
       ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(232,16-232,70)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(232,16-232,70)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(232,16-232,70)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(232,16-232,70)
        (Prims.precedes
         U_zero
         U_zero
         (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
         (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
         @x2
         x_b7e5de572d8603e64ece0cd9fa03750b_1))
       ;; def=FStar.FiniteSet.Base.fst(227,77-232,111); use=FStar.FiniteSet.Base.fst(232,16-232,70)
       (and
        ;; def=FStar.FiniteSet.Base.fst(227,77-227,79); use=FStar.FiniteSet.Base.fst(232,16-232,70)
        (Valid
         ;; def=FStar.FiniteSet.Base.fst(227,77-227,79); use=FStar.FiniteSet.Base.fst(232,16-232,70)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          @x2
          x_b7e5de572d8603e64ece0cd9fa03750b_1))
        ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(232,16-232,70)
        (Valid
         ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(232,16-232,70)
         (Prims.precedes
          U_zero
          U_zero
          (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          @x1
          x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_da7613c4b759a67301f33c0ad4135aaf @x2)))
    :qid refinement_interpretation_Tm_refine_da7613c4b759a67301f33c0ad4135aaf))
  :named refinement_interpretation_Tm_refine_da7613c4b759a67301f33c0ad4135aaf))
; haseq for Tm_refine_da7613c4b759a67301f33c0ad4135aaf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(227,65-232,111); use=FStar.FiniteSet.Base.fst(232,16-232,70)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_da7613c4b759a67301f33c0ad4135aaf @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_da7613c4b759a67301f33c0ad4135aaf @x0))))
    :qid haseqTm_refine_da7613c4b759a67301f33c0ad4135aaf))
  :named haseqTm_refine_da7613c4b759a67301f33c0ad4135aaf))
; Encoding query formula : (forall (_:
;     Prims.squash (FStar.FiniteSet.Base.list_nonrepeating s1 /\
;         FStar.FiniteSet.Base.list_nonrepeating s2 /\
;         (forall (x: a). FStar.List.Tot.Base.mem x s1 <==> FStar.List.Tot.Base.mem x s2))).
;     (* - Could not prove post-condition *) Prims.hasEq Prims.nat) /\
; (forall (p: Prims.pure_post Prims.unit).
;     FStar.FiniteSet.Base.list_nonrepeating s1 /\ FStar.FiniteSet.Base.list_nonrepeating s2 /\
;     (forall (x: a). FStar.List.Tot.Base.mem x s1 <==> FStar.List.Tot.Base.mem x s2) /\
;     (forall (pure_result: Prims.unit).
;         FStar.List.Tot.Base.length s1 = FStar.List.Tot.Base.length s2 ==> p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (~(Nil? s1) /\ ~(Cons? s1) ==> Prims.l_False) /\
;         (s1 == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(Nil? s1) ==>
;           (forall (b: a) (b: Prims.list a).
;               s1 == b :: b ==>
;               FStar.List.Tot.Base.mem b s2 /\ FStar.FiniteSet.Base.list_nonrepeating s2 /\
;               (forall (any_result: Prims.list a).
;                   s2 == any_result ==>
;                   (forall (any_result:
;                       xs':
;                       Prims.list a
;                         { FStar.FiniteSet.Base.list_nonrepeating xs' /\
;                           FStar.List.Tot.Base.length xs' = FStar.List.Tot.Base.length s2 - 1 /\
;                           (forall (y: a).
;                               FStar.List.Tot.Base.mem y xs' <==>
;                               FStar.List.Tot.Base.mem y s2 /\ y <> b) }).
;                       FStar.FiniteSet.Base.remove_from_nonrepeating_list b s2 == any_result ==>
;                       (FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.remove_from_nonrepeating_list
;                               b
;                               s2) /\
;                         FStar.List.Tot.Base.length (FStar.FiniteSet.Base.remove_from_nonrepeating_list
;                               b
;                               s2) =
;                         FStar.List.Tot.Base.length s2 - 1 /\
;                         (forall (y: a).
;                             FStar.List.Tot.Base.mem y
;                               (FStar.FiniteSet.Base.remove_from_nonrepeating_list b s2) <==>
;                             FStar.List.Tot.Base.mem y s2 /\ y <> b) ==>
;                         a << a \/
;                         (b << s1 \/
;                           b === s1 /\ FStar.FiniteSet.Base.remove_from_nonrepeating_list b s2 << s2)
;                       ) /\
;                       (forall (return_val:
;                           s2: Prims.list a {a << a \/ (b << s1 \/ b === s1 /\ s2 << s2)}).
;                           return_val == FStar.FiniteSet.Base.remove_from_nonrepeating_list b s2 ==>
;                           FStar.FiniteSet.Base.remove_from_nonrepeating_list b s2 == return_val ==>
;                           FStar.FiniteSet.Base.list_nonrepeating b /\
;                           FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.remove_from_nonrepeating_list
;                                 b
;                                 s2) /\
;                           (forall (x: a).
;                               FStar.List.Tot.Base.mem x b <==>
;                               FStar.List.Tot.Base.mem x
;                                 (FStar.FiniteSet.Base.remove_from_nonrepeating_list b s2)) /\
;                           (forall (pure_result: Prims.unit).
;                               FStar.List.Tot.Base.length b =
;                               FStar.List.Tot.Base.length (FStar.FiniteSet.Base.remove_from_nonrepeating_list
;                                     b
;                                     s2) ==>
;                               k pure_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec nonrepeating_lists_with_same_elements_have_same_length’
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
   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
   (and
    ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(230,2-232,111)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Tm_refine_2b7858c63116956b31b1815f8d2494b4)
       ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(229,22-229,28)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(230,2-232,111)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(230,2-232,111)
         (Prims.hasEq U_zero Prims.nat))))
      :qid @query))
    ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(230,2-232,111)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=FStar.FiniteSet.Base.fst(228,18-228,38); use=FStar.FiniteSet.Base.fst(230,2-232,111)
        (BoxBool_proj_0
         (FStar.FiniteSet.Base.list_nonrepeating
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_b7e5de572d8603e64ece0cd9fa03750b_1))
        ;; def=FStar.FiniteSet.Base.fst(228,42-228,62); use=FStar.FiniteSet.Base.fst(230,2-232,111)
        (BoxBool_proj_0
         (FStar.FiniteSet.Base.list_nonrepeating
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_b7e5de572d8603e64ece0cd9fa03750b_2))
        ;; def=FStar.FiniteSet.Base.fst(228,66-228,108); use=FStar.FiniteSet.Base.fst(230,2-232,111)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=FStar.FiniteSet.Base.fst(228,77-228,107); use=FStar.FiniteSet.Base.fst(230,2-232,111)
           (iff
            ;; def=FStar.FiniteSet.Base.fst(228,77-228,89); use=FStar.FiniteSet.Base.fst(230,2-232,111)
            (BoxBool_proj_0
             (FStar.List.Tot.Base.mem
              x_9cd1733a5204f989dbb2f01d5984df93_0
              @x1
              x_b7e5de572d8603e64ece0cd9fa03750b_1))
            ;; def=FStar.FiniteSet.Base.fst(228,95-228,107); use=FStar.FiniteSet.Base.fst(230,2-232,111)
            (BoxBool_proj_0
             (FStar.List.Tot.Base.mem
              x_9cd1733a5204f989dbb2f01d5984df93_0
              @x1
              x_b7e5de572d8603e64ece0cd9fa03750b_2))))
          :qid @query.2))
        ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(230,2-232,111)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_2 (HasType @x1 Prims.unit))
            ;; def=FStar.FiniteSet.Base.fst(229,18-229,47); use=FStar.FiniteSet.Base.fst(230,2-232,111)
            (or
             label_3
             ;; def=FStar.FiniteSet.Base.fst(229,18-229,47); use=FStar.FiniteSet.Base.fst(230,2-232,111)
             (=
              (FStar.List.Tot.Base.length
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_1)
              (FStar.List.Tot.Base.length
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_2))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(230,2-232,111)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(230,2-232,111)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(230,2-232,111)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(230,2-232,111)
             (ApplyTT @x0 @x1)))
          :qid @query.3)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.FiniteSet.Base.fst(230,2-232,111)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=FStar.FiniteSet.Base.fst(230,2-232,111)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=FStar.FiniteSet.Base.fst(230,2-232,111)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=FStar.FiniteSet.Base.fst(230,2-232,111)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(230,2-232,111)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(230,2-232,111)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.5)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(230,2-232,111)
          (and
           (implies
            ;; def=FStar.FiniteSet.Base.fst(227,77-227,79); use=FStar.FiniteSet.Base.fst(230,8-230,10)
            (and
             ;; def=FStar.FiniteSet.Base.fst(227,77-227,79); use=FStar.FiniteSet.Base.fst(230,8-230,10)
             (not
              ;; def=FStar.FiniteSet.Base.fst(227,77-227,79); use=FStar.FiniteSet.Base.fst(230,8-230,10)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_1)))
             ;; def=FStar.FiniteSet.Base.fst(227,77-227,79); use=FStar.FiniteSet.Base.fst(230,8-230,10)
             (not
              ;; def=FStar.FiniteSet.Base.fst(227,77-227,79); use=FStar.FiniteSet.Base.fst(230,8-230,10)
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_b7e5de572d8603e64ece0cd9fa03750b_1))))
            label_4)
           (implies
            ;; def=FStar.FiniteSet.Base.fst(227,77-231,6); use=FStar.FiniteSet.Base.fst(230,8-231,6)
            (=
             x_b7e5de572d8603e64ece0cd9fa03750b_1
             (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
            ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(230,2-232,111)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(230,2-232,111)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(230,2-232,111)
                (ApplyTT @x1 @x2)))
              :qid @query.6)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.FiniteSet.Base.fst(230,2-232,111)
            (not
             ;; def=FStar.FiniteSet.Base.fst(227,77-227,79); use=FStar.FiniteSet.Base.fst(230,8-230,10)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_1)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(230,2-232,111)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
               ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(230,2-232,111)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                   ;; def=FStar.FiniteSet.Base.fst(227,77-232,12); use=FStar.FiniteSet.Base.fst(230,8-232,12)
                   (=
                    x_b7e5de572d8603e64ece0cd9fa03750b_1
                    (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(230,2-232,111)
                  (and
                   ;; def=FStar.FiniteSet.Base.fst(220,70-220,82); use=FStar.FiniteSet.Base.fst(232,108-232,110)
                   (or
                    label_5
                    ;; def=FStar.FiniteSet.Base.fst(220,70-220,82); use=FStar.FiniteSet.Base.fst(232,108-232,110)
                    (BoxBool_proj_0
                     (FStar.List.Tot.Base.mem
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      @x2
                      x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                   ;; def=FStar.FiniteSet.Base.fst(220,86-220,106); use=FStar.FiniteSet.Base.fst(232,108-232,110)
                   (or
                    label_6
                    ;; def=FStar.FiniteSet.Base.fst(220,86-220,106); use=FStar.FiniteSet.Base.fst(232,108-232,110)
                    (BoxBool_proj_0
                     (FStar.FiniteSet.Base.list_nonrepeating
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(230,2-232,111)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                       ;; def=FStar.FiniteSet.Base.fst(220,59-227,92); use=FStar.FiniteSet.Base.fst(230,2-232,111)
                       (= x_b7e5de572d8603e64ece0cd9fa03750b_2 @x4))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(230,2-232,111)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 (Tm_refine_a476e436fb94ba146c81414d79ef0e1e @x2))
                          ;; def=FStar.FiniteSet.Base.fst(227,65-232,111); use=FStar.FiniteSet.Base.fst(230,2-232,111)
                          (=
                           (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            @x2
                            x_b7e5de572d8603e64ece0cd9fa03750b_2)
                           @x5))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(230,2-232,111)
                         (and
                          (implies
                           ;; def=FStar.FiniteSet.Base.fst(221,17-223,71); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                           (and
                            ;; def=FStar.FiniteSet.Base.fst(221,17-221,38); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                            (BoxBool_proj_0
                             (FStar.FiniteSet.Base.list_nonrepeating
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               @x2
                               x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                            ;; def=FStar.FiniteSet.Base.fst(222,18-222,52); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                            (=
                             (FStar.List.Tot.Base.length
                              U_zero
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               @x2
                               x_b7e5de572d8603e64ece0cd9fa03750b_2))
                             (Prims.op_Subtraction
                              (FStar.List.Tot.Base.length
                               U_zero
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_b7e5de572d8603e64ece0cd9fa03750b_2)
                              (BoxInt 1)))
                            ;; def=FStar.FiniteSet.Base.fst(223,18-223,71); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                            (forall ((@x6 Term))
                             (! (implies
                               (HasType @x6 x_9cd1733a5204f989dbb2f01d5984df93_0)
                               ;; def=FStar.FiniteSet.Base.fst(223,29-223,70); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                               (iff
                                ;; def=FStar.FiniteSet.Base.fst(223,29-223,42); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                                (BoxBool_proj_0
                                 (FStar.List.Tot.Base.mem
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x6
                                  (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   @x2
                                   x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                                ;; def=FStar.FiniteSet.Base.fst(223,48-223,70); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                                (and
                                 ;; def=FStar.FiniteSet.Base.fst(223,48-223,60); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                                 (BoxBool_proj_0
                                  (FStar.List.Tot.Base.mem
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   @x6
                                   x_b7e5de572d8603e64ece0cd9fa03750b_2))
                                 ;; def=FStar.FiniteSet.Base.fst(223,64-223,70); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                                 (not (= @x6 @x2)))))
                              :qid @query.11)))
                           ;; def=FStar.FiniteSet.Base.fst(227,65-232,111); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                           (or
                            label_7
                            ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                            (Valid
                             ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                             (Prims.precedes
                              (U_succ U_zero)
                              (U_succ U_zero)
                              Prims.eqtype
                              Prims.eqtype
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_9cd1733a5204f989dbb2f01d5984df93_0))
                            ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                            (Valid
                             ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                             (Prims.precedes
                              U_zero
                              U_zero
                              (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                              (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                              @x3
                              x_b7e5de572d8603e64ece0cd9fa03750b_1))
                            ;; def=FStar.FiniteSet.Base.fst(227,77-232,111); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                            (and
                             ;; def=FStar.FiniteSet.Base.fst(227,77-227,79); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                             (Valid
                              ;; def=FStar.FiniteSet.Base.fst(227,77-227,79); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                              (Prims.op_Equals_Equals_Equals
                               U_zero
                               (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               @x3
                               x_b7e5de572d8603e64ece0cd9fa03750b_1))
                             ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                             (Valid
                              ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(232,74-232,111)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                @x2
                                x_b7e5de572d8603e64ece0cd9fa03750b_2)
                               x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
                          ;; def=Prims.fst(322,2-322,58); use=FStar.FiniteSet.Base.fst(230,2-232,111)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 (Tm_refine_da7613c4b759a67301f33c0ad4135aaf @x3))
                              ;; def=Prims.fst(322,26-322,41); use=FStar.FiniteSet.Base.fst(230,2-232,111)
                              (=
                               @x6
                               (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                @x2
                                x_b7e5de572d8603e64ece0cd9fa03750b_2))
                              ;; def=FStar.FiniteSet.Base.fst(227,90-232,111); use=FStar.FiniteSet.Base.fst(230,2-232,111)
                              (=
                               (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                @x2
                                x_b7e5de572d8603e64ece0cd9fa03750b_2)
                               @x6))
                             ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                             (and
                              ;; def=FStar.FiniteSet.Base.fst(228,18-228,38); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                              (or
                               label_8
                               ;; def=FStar.FiniteSet.Base.fst(228,18-228,38); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                               (BoxBool_proj_0
                                (FStar.FiniteSet.Base.list_nonrepeating
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 @x3)))
                              ;; def=FStar.FiniteSet.Base.fst(228,42-228,62); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                              (or
                               label_9
                               ;; def=FStar.FiniteSet.Base.fst(228,42-228,62); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                               (BoxBool_proj_0
                                (FStar.FiniteSet.Base.list_nonrepeating
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x2
                                  x_b7e5de572d8603e64ece0cd9fa03750b_2))))
                              ;; def=FStar.FiniteSet.Base.fst(228,66-228,108); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                              (forall ((@x7 Term))
                               (! (implies
                                 (HasType @x7 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                 ;; def=FStar.FiniteSet.Base.fst(228,77-228,107); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                                 (or
                                  label_10
                                  ;; def=FStar.FiniteSet.Base.fst(228,77-228,107); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                                  (iff
                                   ;; def=FStar.FiniteSet.Base.fst(228,77-228,89); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     @x3))
                                   ;; def=FStar.FiniteSet.Base.fst(228,95-228,107); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      @x2
                                      x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
                                :qid @query.13))
                              ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType @x7 Prims.unit)
                                  ;; def=FStar.FiniteSet.Base.fst(229,18-229,47); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                                  (=
                                   (FStar.List.Tot.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x3)
                                   (FStar.List.Tot.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x2
                                     x_b7e5de572d8603e64ece0cd9fa03750b_2))))
                                 ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                                 (Valid
                                  ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(232,16-232,70)
                                  (ApplyTT @x1 @x7)))
                                :qid @query.14))))
                            :qid @query.12))))
                        :qid @query.10)))
                     :qid @query.9))))
                 :qid @query.8)))
              :qid @query.7)))))
         :qid @query.4)))
      :qid @query.1))))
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

; QUERY ID: (FStar.FiniteSet.Base.nonrepeating_lists_with_same_elements_have_same_length, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4d70260530406722cbd7b94e1c179e99 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(227,65-232,111); use=FStar.FiniteSet.Base.fst(227,65-232,111)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_4d70260530406722cbd7b94e1c179e99 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4d70260530406722cbd7b94e1c179e99 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4d70260530406722cbd7b94e1c179e99))
  :named refinement_kinding_Tm_refine_4d70260530406722cbd7b94e1c179e99))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(227,65-232,111); use=FStar.FiniteSet.Base.fst(227,65-232,111)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4d70260530406722cbd7b94e1c179e99 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(227,65-232,111); use=FStar.FiniteSet.Base.fst(227,65-232,111)
      ;; def=FStar.FiniteSet.Base.fst(227,65-232,111); use=FStar.FiniteSet.Base.fst(227,65-232,111)
      (or
       ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(230,2-232,111)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(230,2-232,111)
        (Prims.precedes (U_succ U_zero) (U_succ U_zero) Prims.eqtype Prims.eqtype @x2 @x3))
       ;; def=FStar.FiniteSet.Base.fst(227,65-232,111); use=FStar.FiniteSet.Base.fst(227,65-232,111)
       (and
        ;; def=FStar.FiniteSet.Base.fst(227,65-227,66); use=FStar.FiniteSet.Base.fst(227,65-227,66)
        (Valid
         ;; def=FStar.FiniteSet.Base.fst(227,65-227,66); use=FStar.FiniteSet.Base.fst(227,65-227,66)
         (Prims.op_Equals_Equals_Equals (U_succ U_zero) Prims.eqtype Prims.eqtype @x2 @x3))
        ;; def=FStar.FiniteSet.Base.fst(227,77-232,111); use=FStar.FiniteSet.Base.fst(227,77-232,111)
        (or
         ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(230,2-232,111)
         (Valid
          ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(230,2-232,111)
          (Prims.precedes U_zero U_zero (Prims.list U_zero @x2) (Prims.list U_zero @x3) @x4 @x5))
         ;; def=FStar.FiniteSet.Base.fst(227,77-232,111); use=FStar.FiniteSet.Base.fst(227,77-232,111)
         (and
          ;; def=FStar.FiniteSet.Base.fst(227,77-227,79); use=FStar.FiniteSet.Base.fst(227,77-227,79)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(227,77-227,79); use=FStar.FiniteSet.Base.fst(227,77-227,79)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero @x3)
            @x4
            @x5))
          ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(230,2-232,111)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(230,2-232,111); use=FStar.FiniteSet.Base.fst(230,2-232,111)
           (Prims.precedes U_zero U_zero (Prims.list U_zero @x2) (Prims.list U_zero @x3) @x1 @x6))))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_4d70260530406722cbd7b94e1c179e99 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_4d70260530406722cbd7b94e1c179e99))
  :named refinement_interpretation_Tm_refine_4d70260530406722cbd7b94e1c179e99))
; haseq for Tm_refine_4d70260530406722cbd7b94e1c179e99
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(227,65-232,111); use=FStar.FiniteSet.Base.fst(227,65-232,111)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4d70260530406722cbd7b94e1c179e99 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4d70260530406722cbd7b94e1c179e99 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_4d70260530406722cbd7b94e1c179e99))
  :named haseqTm_refine_4d70260530406722cbd7b94e1c179e99))
(declare-fun Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(228,18-228,108); use=FStar.FiniteSet.Base.fst(228,2-228,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08))
  :named refinement_kinding_Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(228,18-228,108); use=FStar.FiniteSet.Base.fst(228,2-228,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(228,18-228,38); use=FStar.FiniteSet.Base.fst(228,2-228,7)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.list_nonrepeating @x2 @x3))
      ;; def=FStar.FiniteSet.Base.fst(228,42-228,62); use=FStar.FiniteSet.Base.fst(228,2-228,7)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.list_nonrepeating @x2 @x4))
      ;; def=FStar.FiniteSet.Base.fst(228,66-228,108); use=FStar.FiniteSet.Base.fst(228,2-228,7)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=FStar.FiniteSet.Base.fst(228,77-228,107); use=FStar.FiniteSet.Base.fst(228,2-228,7)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(228,77-228,89); use=FStar.FiniteSet.Base.fst(228,2-228,7)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x3))
          ;; def=FStar.FiniteSet.Base.fst(228,95-228,107); use=FStar.FiniteSet.Base.fst(228,2-228,7)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x5 @x4))))
        :qid refinement_interpretation_Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08))
  :named refinement_interpretation_Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08))
; haseq for Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(228,18-228,108); use=FStar.FiniteSet.Base.fst(228,2-228,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08 @x0 @x1 @x2))))
    :qid haseqTm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08))
  :named haseqTm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08))
; Encoding query formula : forall (a: Prims.eqtype)
;   (s1: Prims.list a)
;   (s2: Prims.list a)
;   (a: Prims.eqtype)
;   (s1: Prims.list a)
;   (s2: Prims.list a {a << a \/ a === a /\ (s1 << s1 \/ s1 === s1 /\ s2 << s2)})
;   (_:
;   Prims.squash (FStar.FiniteSet.Base.list_nonrepeating s1 /\
;       FStar.FiniteSet.Base.list_nonrepeating s2 /\
;       (forall (x: a). FStar.List.Tot.Base.mem x s1 <==> FStar.List.Tot.Base.mem x s2))).
;   (* - Could not prove post-condition *) Prims.hasEq Prims.nat
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec nonrepeating_lists_with_same_elements_have_same_length’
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
   ;; def=FStar.FiniteSet.Base.fst(227,0-232,111); use=FStar.FiniteSet.Base.fst(227,0-232,111)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Prims.list U_zero @x0))
       (HasType @x2 (Prims.list U_zero @x0))
       (HasType @x3 Prims.eqtype)
       (HasType @x4 (Prims.list U_zero @x3))
       (HasType @x5 (Tm_refine_4d70260530406722cbd7b94e1c179e99 @x3 @x0 @x4 @x1 @x2))
       (HasType @x6 (Tm_refine_d9f73e0e9cf4f5856ccb40e2a46fdf08 @x3 @x4 @x5)))
      ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(229,22-229,28)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(229,22-229,28)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(229,22-229,28)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (FStar.FiniteSet.Base.nonrepeating_lists_with_same_elements_have_same_length, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.insert_member_cardinality_fact (Dummy_sort) Term)
(declare-fun Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 (Term Term) Term)
(declare-fun Tm_abs_2226c2b9d8afa24bce571d7925345c66 () Term)
(declare-fun Tm_abs_de1f265863e6aef7d88920e02c8dc9cf (Term) Term)
; Equation for FStar.FiniteSet.Base.insert_member_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
     (FStar.FiniteSet.Base.insert_member_cardinality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_2226c2b9d8afa24bce571d7925345c66))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
      (FStar.FiniteSet.Base.insert_member_cardinality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.insert_member_cardinality_fact))
  :named defn_equation_FStar.FiniteSet.Base.insert_member_cardinality_fact))
; Equation for FStar.FiniteSet.Base.insert_member_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
      (FStar.FiniteSet.Base.insert_member_cardinality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(233,2-234,56); use=FStar.FiniteSet.Base.fsti(233,2-234,56)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 @x1)
         ;; def=FStar.FiniteSet.Base.fsti(234,4-234,11); use=FStar.FiniteSet.Base.fsti(234,4-234,11)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x3 @x2)))
        ;; def=FStar.FiniteSet.Base.fsti(234,16-234,56); use=FStar.FiniteSet.Base.fsti(234,16-234,56)
        (=
         (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.insert @x1 @x3 @x2))
         (FStar.FiniteSet.Base.cardinality @x1 @x2)))
       :pattern ((FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.insert @x1 @x3 @x2)))
       :qid equation_FStar.FiniteSet.Base.insert_member_cardinality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
      (FStar.FiniteSet.Base.insert_member_cardinality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.insert_member_cardinality_fact))
  :named equation_FStar.FiniteSet.Base.insert_member_cardinality_fact))
; interpretation_Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(233,32-234,56); use=FStar.FiniteSet.Base.fsti(233,32-234,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 @x1 @x2) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t
       (Prims.op_Equality
        Prims.nat
        (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.insert @x1 @x0 @x2))
        (FStar.FiniteSet.Base.cardinality @x1 @x2)))))
    :pattern ((ApplyTT (Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5))
  :named interpretation_Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5))
; interpretation_Tm_abs_2226c2b9d8afa24bce571d7925345c66
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(233,21-234,56); use=FStar.FiniteSet.Base.fsti(233,21-234,56)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_2226c2b9d8afa24bce571d7925345c66 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_de1f265863e6aef7d88920e02c8dc9cf @x0)))
    :pattern ((ApplyTT Tm_abs_2226c2b9d8afa24bce571d7925345c66 @x0))
    :qid interpretation_Tm_abs_2226c2b9d8afa24bce571d7925345c66))
  :named interpretation_Tm_abs_2226c2b9d8afa24bce571d7925345c66))
; interpretation_Tm_abs_de1f265863e6aef7d88920e02c8dc9cf
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(233,32-234,56); use=FStar.FiniteSet.Base.fsti(233,32-234,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_de1f265863e6aef7d88920e02c8dc9cf @x1) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_de1f265863e6aef7d88920e02c8dc9cf @x1) @x0))
    :qid interpretation_Tm_abs_de1f265863e6aef7d88920e02c8dc9cf))
  :named interpretation_Tm_abs_de1f265863e6aef7d88920e02c8dc9cf))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_2226c2b9d8afa24bce571d7925345c66))
   ;; def=FStar.FiniteSet.Base.fsti(233,2-234,56); use=FStar.FiniteSet.Base.fsti(233,2-234,56)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 @x0)
       ;; def=FStar.FiniteSet.Base.fsti(234,4-234,11); use=FStar.FiniteSet.Base.fsti(234,4-234,11)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 @x1)))
      ;; def=FStar.FiniteSet.Base.fsti(234,16-234,56); use=FStar.FiniteSet.Base.fsti(234,16-234,56)
      (=
       (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.insert @x0 @x2 @x1))
       (FStar.FiniteSet.Base.cardinality @x0 @x1)))
     :pattern ((FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.insert @x0 @x2 @x1)))
     :qid l_quant_interp_c2f1aec8e45bc2945522fa738d022b9a)))
  :named l_quant_interp_c2f1aec8e45bc2945522fa738d022b9a))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_member_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_member_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_member_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.insert_member_cardinality_fact))
; typing_Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(233,32-234,56); use=FStar.FiniteSet.Base.fsti(233,32-234,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 @x0 @x1))
    :qid typing_Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5))
  :named typing_Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5))
; typing_Tm_abs_2226c2b9d8afa24bce571d7925345c66
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_2226c2b9d8afa24bce571d7925345c66 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_2226c2b9d8afa24bce571d7925345c66))
; typing_Tm_abs_de1f265863e6aef7d88920e02c8dc9cf
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(233,32-234,56); use=FStar.FiniteSet.Base.fsti(233,32-234,56)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_de1f265863e6aef7d88920e02c8dc9cf @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_de1f265863e6aef7d88920e02c8dc9cf @x0))
    :qid typing_Tm_abs_de1f265863e6aef7d88920e02c8dc9cf))
  :named typing_Tm_abs_de1f265863e6aef7d88920e02c8dc9cf))
(push) ;; push{1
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



; _: squash (mem x s) -> prop
(declare-fun Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065 (Term Term Term) Term)
; kinding_Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=FStar.FiniteSet.Base.fst(238,4-242,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065))
  :named kinding_Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=FStar.FiniteSet.Base.fst(238,4-242,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065 @x2 @x3 @x4)))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065))
; interpretation_Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=FStar.FiniteSet.Base.fst(238,4-242,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065 @x1 @x2 @x3))
     (and
      ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=FStar.FiniteSet.Base.fst(238,4-242,5)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Prims.squash (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x2 @x3))))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065 @x1 @x2 @x3)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065))
; s: set a -> Prims.GTot nat
(declare-fun Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 (Term) Term)
; kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@x0 Term))
   (! (HasType (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x2)))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named FStar.FiniteSet.Base_pre_typing_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
; interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x1))
     ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
     (forall ((@x2 Term))
      (! (implies (HasType @x2 (FStar.FiniteSet.Base.set @x1)) (HasType (ApplyTT @x0 @x2) Prims.nat))
       :pattern ((ApplyTT @x0 @x2))
       :qid FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x1)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
(declare-fun Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 (Term) Term)
; typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(68,2-68,28); use=FStar.FiniteSet.Base.fst(68,2-68,28)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x0)
     (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0))
    :pattern ((Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x0))
    :qid typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
  :named typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
; interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(68,2-68,28); use=FStar.FiniteSet.Base.fst(68,2-68,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x1) @x0)
     (FStar.List.Tot.Base.length U_zero @x1 (FStar.FiniteSet.Base.set_as_list @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x1) @x0))
    :qid interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
  :named interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.FiniteSet.Base.cardinality@tok))
  :named @kick_partial_app_583621cd1cf3ee83dc07a560ed54e3d3))

(declare-fun Tm_abs_6c47376893196c90cafccc6cbb845a95 (Term Term Term) Term)
; typing_Tm_abs_6c47376893196c90cafccc6cbb845a95
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(238,26-238,66); use=FStar.FiniteSet.Base.fst(238,26-238,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_6c47376893196c90cafccc6cbb845a95 @x0 @x1 @x2)
     (Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065 @x0 @x1 @x2))
    :pattern ((Tm_abs_6c47376893196c90cafccc6cbb845a95 @x0 @x1 @x2))
    :qid typing_Tm_abs_6c47376893196c90cafccc6cbb845a95))
  :named typing_Tm_abs_6c47376893196c90cafccc6cbb845a95))
; interpretation_Tm_abs_6c47376893196c90cafccc6cbb845a95
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(238,26-238,66); use=FStar.FiniteSet.Base.fst(238,26-238,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6c47376893196c90cafccc6cbb845a95 @x1 @x2 @x3) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.nat
       (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.insert @x1 @x2 @x3))
       (FStar.FiniteSet.Base.cardinality @x1 @x3))))
    :pattern ((ApplyTT (Tm_abs_6c47376893196c90cafccc6cbb845a95 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6c47376893196c90cafccc6cbb845a95))
  :named interpretation_Tm_abs_6c47376893196c90cafccc6cbb845a95))




; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 @x0 @x1)))
     ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
     (forall ((@x2 Term))
      (! (implies
        (and
         (HasType @x2 @x0)
         ;; def=FStar.FiniteSet.Base.fst(236,50-236,57); use=FStar.FiniteSet.Base.fst(236,50-236,57)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 @x1)))
        ;; def=FStar.FiniteSet.Base.fst(236,62-236,102); use=FStar.FiniteSet.Base.fst(236,62-236,102)
        (=
         (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.insert @x0 @x2 @x1))
         (FStar.FiniteSet.Base.cardinality @x0 @x1)))
       :qid l_quant_interp_4595cdc047536a89530e99eeaeedd1f1.1)))
    :pattern ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 @x0 @x1))))
    :qid l_quant_interp_4595cdc047536a89530e99eeaeedd1f1))
  :named l_quant_interp_4595cdc047536a89530e99eeaeedd1f1))


(declare-fun Tm_refine_b808248b13d71650294ef3fae93fc671 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_b808248b13d71650294ef3fae93fc671 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b808248b13d71650294ef3fae93fc671 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b808248b13d71650294ef3fae93fc671))
  :named refinement_kinding_Tm_refine_b808248b13d71650294ef3fae93fc671))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b808248b13d71650294ef3fae93fc671 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.FiniteSet.Base.set @x2))
          (HasType @x4 @x2)
          ;; def=FStar.FiniteSet.Base.fst(236,50-236,57); use=FStar.FiniteSet.Base.fst(236,2-242,5)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x2 @x4 @x3)))
         ;; def=FStar.FiniteSet.Base.fst(236,62-236,102); use=FStar.FiniteSet.Base.fst(236,2-242,5)
         (=
          (FStar.FiniteSet.Base.cardinality @x2 (FStar.FiniteSet.Base.insert @x2 @x4 @x3))
          (FStar.FiniteSet.Base.cardinality @x2 @x3)))
        :qid refinement_interpretation_Tm_refine_b808248b13d71650294ef3fae93fc671.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b808248b13d71650294ef3fae93fc671 @x2)))
    :qid refinement_interpretation_Tm_refine_b808248b13d71650294ef3fae93fc671))
  :named refinement_interpretation_Tm_refine_b808248b13d71650294ef3fae93fc671))
; haseq for Tm_refine_b808248b13d71650294ef3fae93fc671
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b808248b13d71650294ef3fae93fc671 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b808248b13d71650294ef3fae93fc671 @x0))))
    :qid haseqTm_refine_b808248b13d71650294ef3fae93fc671))
  :named haseqTm_refine_b808248b13d71650294ef3fae93fc671))
; x: eqtype -> squash (forall (s: set x) (x: x). mem x s ==> cardinality (insert x s) = cardinality s)
(declare-fun Tm_arrow_8c18e52b0084aa90849383babee39878 () Term)
; kinding_Tm_arrow_8c18e52b0084aa90849383babee39878
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_8c18e52b0084aa90849383babee39878 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_8c18e52b0084aa90849383babee39878))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(236,23-236,29); use=FStar.FiniteSet.Base.fst(236,2-242,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_8c18e52b0084aa90849383babee39878)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_8c18e52b0084aa90849383babee39878))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_8c18e52b0084aa90849383babee39878))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_8c18e52b0084aa90849383babee39878))
; interpretation_Tm_arrow_8c18e52b0084aa90849383babee39878
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(236,23-236,29); use=FStar.FiniteSet.Base.fst(236,2-242,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_8c18e52b0084aa90849383babee39878)
     (and
      ;; def=FStar.FiniteSet.Base.fst(236,23-236,29); use=FStar.FiniteSet.Base.fst(236,2-242,5)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_b808248b13d71650294ef3fae93fc671 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_8c18e52b0084aa90849383babee39878.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_8c18e52b0084aa90849383babee39878))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_8c18e52b0084aa90849383babee39878))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_8c18e52b0084aa90849383babee39878))
(declare-fun Tm_refine_d087fce828f6c55420b202f018f783de () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_d087fce828f6c55420b202f018f783de (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_d087fce828f6c55420b202f018f783de))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(236,2-242,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_d087fce828f6c55420b202f018f783de)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(236,2-242,5)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.eqtype)
         ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
         (forall ((@x3 Term) (@x4 Term))
          (! (implies
            (and
             (HasType @x3 (FStar.FiniteSet.Base.set @x2))
             (HasType @x4 @x2)
             ;; def=FStar.FiniteSet.Base.fst(236,50-236,57); use=FStar.FiniteSet.Base.fst(236,2-242,5)
             (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x2 @x4 @x3)))
            ;; def=FStar.FiniteSet.Base.fst(236,62-236,102); use=FStar.FiniteSet.Base.fst(236,2-242,5)
            (=
             (FStar.FiniteSet.Base.cardinality @x2 (FStar.FiniteSet.Base.insert @x2 @x4 @x3))
             (FStar.FiniteSet.Base.cardinality @x2 @x3)))
           :qid refinement_interpretation_Tm_refine_d087fce828f6c55420b202f018f783de.2)))
        :qid refinement_interpretation_Tm_refine_d087fce828f6c55420b202f018f783de.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_d087fce828f6c55420b202f018f783de))
    :qid refinement_interpretation_Tm_refine_d087fce828f6c55420b202f018f783de))
  :named refinement_interpretation_Tm_refine_d087fce828f6c55420b202f018f783de))
; haseq for Tm_refine_d087fce828f6c55420b202f018f783de
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_d087fce828f6c55420b202f018f783de))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_d087fce828f6c55420b202f018f783de))





; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.FiniteSet.Base.set @x0)
       (Tm_abs_de1f265863e6aef7d88920e02c8dc9cf @x0)))
     ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and
         (HasType @x1 (FStar.FiniteSet.Base.set @x0))
         (HasType @x2 @x0)
         ;; def=FStar.FiniteSet.Base.fst(236,50-236,57); use=FStar.FiniteSet.Base.fst(236,50-236,57)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 @x1)))
        ;; def=FStar.FiniteSet.Base.fst(236,62-236,102); use=FStar.FiniteSet.Base.fst(236,62-236,102)
        (=
         (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.insert @x0 @x2 @x1))
         (FStar.FiniteSet.Base.cardinality @x0 @x1)))
       :qid l_quant_interp_3b558264c6617b881907f7fcbf95dd62.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.FiniteSet.Base.set @x0)
        (Tm_abs_de1f265863e6aef7d88920e02c8dc9cf @x0))))
    :qid l_quant_interp_3b558264c6617b881907f7fcbf95dd62))
  :named l_quant_interp_3b558264c6617b881907f7fcbf95dd62))


; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.insert_member_cardinality_fact ==> p pure_result) ==>
;     (forall (a: Prims.eqtype).
;         (* - Could not prove post-condition *)
;         forall (s: FStar.FiniteSet.Base.set a).
;           (* - Could not prove post-condition *)
;           forall (x: a).
;             (* - Could not prove post-condition *)
;             FStar.FiniteSet.Base.mem x s ==> Prims.hasEq Prims.nat) /\
;     (forall (any_result: (_: Prims.eqtype -> Prims.prop)).
;         (fun a ->
;             forall (s: FStar.FiniteSet.Base.set a) (x: a).
;               FStar.FiniteSet.Base.mem x s ==>
;               FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.insert x s) =
;               FStar.FiniteSet.Base.cardinality s) ==
;         any_result ==>
;         (forall (a: Prims.eqtype).
;             (* - Could not prove post-condition *)
;             (forall (s: FStar.FiniteSet.Base.set a).
;                 (* - Could not prove post-condition *)
;                 forall (x: a).
;                   (* - Could not prove post-condition *)
;                   FStar.FiniteSet.Base.mem x s ==> Prims.hasEq Prims.nat) /\
;             (forall (any_result: (_: FStar.FiniteSet.Base.set a -> Prims.prop)).
;                 (fun s ->
;                     forall (x: a).
;                       FStar.FiniteSet.Base.mem x s ==>
;                       FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.insert x s) =
;                       FStar.FiniteSet.Base.cardinality s) ==
;                 any_result ==>
;                 (forall (s: FStar.FiniteSet.Base.set a).
;                     (* - Could not prove post-condition *)
;                     (forall (x: a).
;                         (* - Could not prove post-condition *)
;                         FStar.FiniteSet.Base.mem x s ==> Prims.hasEq Prims.nat) /\
;                     (forall (any_result: (_: a -> Prims.prop)).
;                         (fun x ->
;                             FStar.FiniteSet.Base.mem x s ==>
;                             FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.insert x s) =
;                             FStar.FiniteSet.Base.cardinality s) ==
;                         any_result ==>
;                         (forall (x: a).
;                             (* - Could not prove post-condition *)
;                             (FStar.FiniteSet.Base.mem x s ==> Prims.hasEq Prims.nat) /\
;                             (forall (_: Prims.squash (FStar.FiniteSet.Base.mem x s)).
;                                 (* - Could not prove post-condition *) Prims.hasEq Prims.nat) /\
;                             (forall (any_result:
;                                 (_: Prims.squash (FStar.FiniteSet.Base.mem x s) -> Prims.prop)).
;                                 (fun _ ->
;                                     FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.insert x
;                                           s) =
;                                     FStar.FiniteSet.Base.cardinality s) ==
;                                 any_result ==>
;                                 (forall (_: Prims.squash (FStar.FiniteSet.Base.mem x s)).
;                                     (* - Could not prove post-condition *)
;                                     forall (pure_result: Prims.unit).
;                                       (fun s ->
;                                           FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list
;                                                 s)
;                                           <:
;                                           Prims.GTot Prims.nat) ==
;                                       FStar.FiniteSet.Base.cardinality ==>
;                                       (forall (any_result: Prims.list a).
;                                           FStar.FiniteSet.Base.set_as_list s == any_result ==>
;                                           (forall (any_result: Prims.list a).
;                                               FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.insert
;                                                     x
;                                                     s) ==
;                                               any_result ==>
;                                               FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.set_as_list
;                                                     s) /\
;                                               FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.set_as_list
;                                                     (FStar.FiniteSet.Base.insert x s)) /\
;                                               (forall (x: a).
;                                                   FStar.List.Tot.Base.mem x
;                                                     (FStar.FiniteSet.Base.set_as_list s) <==>
;                                                   FStar.List.Tot.Base.mem x
;                                                     (FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.insert
;                                                             x
;                                                             s))) /\
;                                               (forall (pure_result: Prims.unit).
;                                                   FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list
;                                                         s) =
;                                                   FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list
;                                                         (FStar.FiniteSet.Base.insert x s)) ==>
;                                                   FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.insert
;                                                         x
;                                                         s) =
;                                                   FStar.FiniteSet.Base.cardinality s)))))))))) /\
;         (forall (any_result:
;             (x: Prims.eqtype
;                 -> Prims.squash (forall (s: FStar.FiniteSet.Base.set x) (x: x).
;                         FStar.FiniteSet.Base.mem x s ==>
;                         FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.insert x s) =
;                         FStar.FiniteSet.Base.cardinality s)))
;             (any_result:
;             Prims.squash (forall (x: Prims.eqtype) (s: FStar.FiniteSet.Base.set x) (x: x).
;                   FStar.FiniteSet.Base.mem x s ==>
;                   FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.insert x s) =
;                   FStar.FiniteSet.Base.cardinality s))
;             (any_result:
;             Prims.squash (forall (x: Prims.eqtype) (s: FStar.FiniteSet.Base.set x) (x: x).
;                   FStar.FiniteSet.Base.mem x s ==>
;                   FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.insert x s) =
;                   FStar.FiniteSet.Base.cardinality s)).
;             p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let insert_member_cardinality_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(236,2-242,5)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(235,8-235,40); use=FStar.FiniteSet.Base.fst(236,2-242,5)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(235,8-235,40); use=FStar.FiniteSet.Base.fst(236,2-242,5)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(235,8-235,40); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                (FStar.FiniteSet.Base.insert_member_cardinality_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(236,2-242,5)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(236,2-242,5)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(236,2-242,5)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(236,2-242,5)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(236,2-242,5)
         (and
          ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.eqtype)
             ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (FStar.FiniteSet.Base.set @x2))
                ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 @x2)
                    ;; def=FStar.FiniteSet.Base.fst(236,50-236,57); use=FStar.FiniteSet.Base.fst(236,50-236,57)
                    (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x2 @x4 @x3)))
                   ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(236,62-236,73)
                   (or
                    label_3
                    ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(236,62-236,73)
                    (Valid
                     ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(236,62-236,73)
                     (Prims.hasEq U_zero Prims.nat))))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(236,2-242,5)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
              ;; def=FStar.Classical.Sugar.fsti(107,7-107,8); use=FStar.FiniteSet.Base.fst(236,2-242,5)
              (= Tm_abs_2226c2b9d8afa24bce571d7925345c66 @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(236,2-242,5)
             (and
              ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Prims.eqtype)
                 ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                 (and
                  ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 (FStar.FiniteSet.Base.set @x3))
                     ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 @x3)
                         ;; def=FStar.FiniteSet.Base.fst(236,50-236,57); use=FStar.FiniteSet.Base.fst(236,50-236,57)
                         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x3 @x5 @x4)))
                        ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(236,62-236,73)
                        (or
                         label_4
                         ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(236,62-236,73)
                         (Valid
                          ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(236,62-236,73)
                          (Prims.hasEq U_zero Prims.nat))))
                       :qid @query.9)))
                    :qid @query.8))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x3))
                      ;; def=FStar.Classical.Sugar.fsti(107,7-107,8); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                      (= (Tm_abs_de1f265863e6aef7d88920e02c8dc9cf @x3) @x4))
                     ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                     (forall ((@x5 Term))
                      (! (implies
                        (HasType @x5 (FStar.FiniteSet.Base.set @x3))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                        (and
                         ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 @x3)
                             ;; def=FStar.FiniteSet.Base.fst(236,50-236,57); use=FStar.FiniteSet.Base.fst(236,50-236,57)
                             (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x3 @x6 @x5)))
                            ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(236,62-236,73)
                            (or
                             label_5
                             ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(236,62-236,73)
                             (Valid
                              ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(236,62-236,73)
                              (Prims.hasEq U_zero Prims.nat))))
                           :qid @query.12))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x3))
                             ;; def=FStar.Classical.Sugar.fsti(107,7-107,8); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                             (= (Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 @x3 @x5) @x6))
                            ;; def=FStar.FiniteSet.Base.fst(236,2-242,5); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                            (forall ((@x7 Term))
                             (! (implies
                               (HasType @x7 @x3)
                               ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(238,4-242,5)
                               (and
                                (implies
                                 ;; def=FStar.FiniteSet.Base.fst(236,50-236,57); use=FStar.FiniteSet.Base.fst(238,4-242,5)
                                 (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x3 @x7 @x5))
                                 ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(236,62-236,73)
                                 (or
                                  label_6
                                  ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(238,4-242,5)
                                  (Valid
                                   ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(238,4-242,5)
                                   (Prims.hasEq U_zero Prims.nat))))
                                ;; def=FStar.FiniteSet.Base.fst(238,4-242,5); use=FStar.FiniteSet.Base.fst(238,4-242,5)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (HasType
                                    @x8
                                    (Prims.squash (Prims.b2t (FStar.FiniteSet.Base.mem @x3 @x7 @x5))))
                                   ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(238,26-238,37)
                                   (or
                                    label_7
                                    ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(238,26-238,37)
                                    (Valid
                                     ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(238,26-238,37)
                                     (Prims.hasEq U_zero Prims.nat))))
                                  :qid @query.15))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(238,4-242,5)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x8
                                     (Tm_arrow_73f70a2cc1269d2b27ec5a74b877e065 @x3 @x7 @x5))
                                    ;; def=FStar.Classical.Sugar.fsti(124,9-124,10); use=FStar.FiniteSet.Base.fst(238,4-242,5)
                                    (= (Tm_abs_6c47376893196c90cafccc6cbb845a95 @x3 @x7 @x5) @x8))
                                   ;; def=FStar.FiniteSet.Base.fst(238,4-242,5); use=FStar.FiniteSet.Base.fst(238,4-242,5)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (HasType
                                       @x9
                                       (Prims.squash
                                        (Prims.b2t (FStar.FiniteSet.Base.mem @x3 @x7 @x5))))
                                      ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(240,6-240,19)
                                      (forall ((@x10 Term))
                                       (! (implies
                                         (and
                                          (HasType @x10 Prims.unit)
                                          ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.FiniteSet.Base.fst(240,6-240,19)
                                          (=
                                           (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x3)
                                           (ApplyTT FStar.FiniteSet.Base.cardinality@tok @x3)))
                                         ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(239,12-242,5)
                                         (forall ((@x11 Term))
                                          (! (implies
                                            (and
                                             (HasType @x11 (Prims.list U_zero @x3))
                                             ;; def=FStar.FiniteSet.Base.fst(227,77-241,76); use=FStar.FiniteSet.Base.fst(239,12-242,5)
                                             (= (FStar.FiniteSet.Base.set_as_list @x3 @x5) @x11))
                                            ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(239,12-242,5)
                                            (forall ((@x12 Term))
                                             (! (implies
                                               (and
                                                (HasType @x12 (Prims.list U_zero @x3))
                                                ;; def=FStar.FiniteSet.Base.fst(227,90-241,103); use=FStar.FiniteSet.Base.fst(239,12-242,5)
                                                (=
                                                 (FStar.FiniteSet.Base.set_as_list
                                                  @x3
                                                  (FStar.FiniteSet.Base.insert @x3 @x7 @x5))
                                                 @x12))
                                               ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(241,6-241,60)
                                               (and
                                                ;; def=FStar.FiniteSet.Base.fst(228,18-228,38); use=FStar.FiniteSet.Base.fst(241,6-241,60)
                                                (or
                                                 label_8
                                                 ;; def=FStar.FiniteSet.Base.fst(228,18-228,38); use=FStar.FiniteSet.Base.fst(241,6-241,60)
                                                 (BoxBool_proj_0
                                                  (FStar.FiniteSet.Base.list_nonrepeating
                                                   @x3
                                                   (FStar.FiniteSet.Base.set_as_list @x3 @x5))))
                                                ;; def=FStar.FiniteSet.Base.fst(228,42-228,62); use=FStar.FiniteSet.Base.fst(241,6-241,60)
                                                (or
                                                 label_9
                                                 ;; def=FStar.FiniteSet.Base.fst(228,42-228,62); use=FStar.FiniteSet.Base.fst(241,6-241,60)
                                                 (BoxBool_proj_0
                                                  (FStar.FiniteSet.Base.list_nonrepeating
                                                   @x3
                                                   (FStar.FiniteSet.Base.set_as_list
                                                    @x3
                                                    (FStar.FiniteSet.Base.insert @x3 @x7 @x5)))))
                                                ;; def=FStar.FiniteSet.Base.fst(228,66-228,108); use=FStar.FiniteSet.Base.fst(241,6-241,60)
                                                (forall ((@x13 Term))
                                                 (! (implies
                                                   (HasType @x13 @x3)
                                                   ;; def=FStar.FiniteSet.Base.fst(228,77-228,107); use=FStar.FiniteSet.Base.fst(241,6-241,60)
                                                   (or
                                                    label_10
                                                    ;; def=FStar.FiniteSet.Base.fst(228,77-228,107); use=FStar.FiniteSet.Base.fst(241,6-241,60)
                                                    (iff
                                                     ;; def=FStar.FiniteSet.Base.fst(228,77-228,89); use=FStar.FiniteSet.Base.fst(241,6-241,60)
                                                     (BoxBool_proj_0
                                                      (FStar.List.Tot.Base.mem
                                                       @x3
                                                       @x13
                                                       (FStar.FiniteSet.Base.set_as_list @x3 @x5)))
                                                     ;; def=FStar.FiniteSet.Base.fst(228,95-228,107); use=FStar.FiniteSet.Base.fst(241,6-241,60)
                                                     (BoxBool_proj_0
                                                      (FStar.List.Tot.Base.mem
                                                       @x3
                                                       @x13
                                                       (FStar.FiniteSet.Base.set_as_list
                                                        @x3
                                                        (FStar.FiniteSet.Base.insert @x3 @x7 @x5)))))))
                                                  :qid @query.21))
                                                ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(241,6-241,60)
                                                (forall ((@x13 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x13 Prims.unit)
                                                    ;; def=FStar.FiniteSet.Base.fst(229,18-229,47); use=FStar.FiniteSet.Base.fst(241,6-241,60)
                                                    (=
                                                     (FStar.List.Tot.Base.length
                                                      U_zero
                                                      @x3
                                                      (FStar.FiniteSet.Base.set_as_list @x3 @x5))
                                                     (FStar.List.Tot.Base.length
                                                      U_zero
                                                      @x3
                                                      (FStar.FiniteSet.Base.set_as_list
                                                       @x3
                                                       (FStar.FiniteSet.Base.insert @x3 @x7 @x5)))))
                                                   ;; def=FStar.FiniteSet.Base.fst(238,26-238,66); use=FStar.FiniteSet.Base.fst(241,6-241,103)
                                                   (or
                                                    label_11
                                                    ;; def=FStar.FiniteSet.Base.fst(238,26-238,66); use=FStar.FiniteSet.Base.fst(241,6-241,103)
                                                    (=
                                                     (FStar.FiniteSet.Base.cardinality
                                                      @x3
                                                      (FStar.FiniteSet.Base.insert @x3 @x7 @x5))
                                                     (FStar.FiniteSet.Base.cardinality @x3 @x5))))
                                                  :qid @query.22))))
                                              :qid @query.20)))
                                           :qid @query.19)))
                                        :qid @query.18)))
                                     :qid @query.17)))
                                  :qid @query.16))))
                              :qid @query.14)))
                           :qid @query.13))))
                       :qid @query.11)))
                    :qid @query.10))))
                :qid @query.7))
              ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(236,2-242,5)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Tm_arrow_8c18e52b0084aa90849383babee39878)
                 ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 Tm_refine_d087fce828f6c55420b202f018f783de)
                    ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                    (forall ((@x5 Term))
                     (! (implies
                       (HasType @x5 Tm_refine_d087fce828f6c55420b202f018f783de)
                       ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                       (Valid
                        ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(236,2-242,5)
                        (ApplyTT @x1 @x5)))
                      :qid @query.25)))
                   :qid @query.24)))
                :qid @query.23))))
            :qid @query.6))))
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

; QUERY ID: (FStar.FiniteSet.Base.insert_member_cardinality_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.insert_nonmember_cardinality_fact (Dummy_sort) Term)
(declare-fun Tm_abs_1f02c590bfc80868a684ab72753df827 (Term Term) Term)
(declare-fun Tm_abs_4b9cb388d2197913b463b889e06d4be8 () Term)
(declare-fun Tm_abs_956e72d74d1562cfe92f3dedd54f3369 (Term) Term)
; Equation for FStar.FiniteSet.Base.insert_nonmember_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
     (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_4b9cb388d2197913b463b889e06d4be8))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
      (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
  :named defn_equation_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
; Equation for FStar.FiniteSet.Base.insert_nonmember_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
      (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(242,2-243,66); use=FStar.FiniteSet.Base.fsti(242,2-243,66)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 @x1)
         (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x3 @x2))))
        ;; def=FStar.FiniteSet.Base.fsti(243,22-243,66); use=FStar.FiniteSet.Base.fsti(243,22-243,66)
        (=
         (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.insert @x1 @x3 @x2))
         (Prims.op_Addition (FStar.FiniteSet.Base.cardinality @x1 @x2) (BoxInt 1))))
       :pattern ((FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.insert @x1 @x3 @x2)))
       :qid equation_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
      (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
  :named equation_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
; interpretation_Tm_abs_1f02c590bfc80868a684ab72753df827
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(242,32-243,66); use=FStar.FiniteSet.Base.fsti(242,32-243,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_1f02c590bfc80868a684ab72753df827 @x1 @x2) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_Negation (FStar.FiniteSet.Base.mem @x1 @x0 @x2)))
      (Prims.b2t
       (Prims.op_Equality
        Prims.int
        (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.insert @x1 @x0 @x2))
        (Prims.op_Addition (FStar.FiniteSet.Base.cardinality @x1 @x2) (BoxInt 1))))))
    :pattern ((ApplyTT (Tm_abs_1f02c590bfc80868a684ab72753df827 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_1f02c590bfc80868a684ab72753df827))
  :named interpretation_Tm_abs_1f02c590bfc80868a684ab72753df827))
; interpretation_Tm_abs_4b9cb388d2197913b463b889e06d4be8
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(242,21-243,66); use=FStar.FiniteSet.Base.fsti(242,21-243,66)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_4b9cb388d2197913b463b889e06d4be8 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_956e72d74d1562cfe92f3dedd54f3369 @x0)))
    :pattern ((ApplyTT Tm_abs_4b9cb388d2197913b463b889e06d4be8 @x0))
    :qid interpretation_Tm_abs_4b9cb388d2197913b463b889e06d4be8))
  :named interpretation_Tm_abs_4b9cb388d2197913b463b889e06d4be8))
; interpretation_Tm_abs_956e72d74d1562cfe92f3dedd54f3369
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(242,32-243,66); use=FStar.FiniteSet.Base.fsti(242,32-243,66)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_956e72d74d1562cfe92f3dedd54f3369 @x1) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_1f02c590bfc80868a684ab72753df827 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_956e72d74d1562cfe92f3dedd54f3369 @x1) @x0))
    :qid interpretation_Tm_abs_956e72d74d1562cfe92f3dedd54f3369))
  :named interpretation_Tm_abs_956e72d74d1562cfe92f3dedd54f3369))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_4b9cb388d2197913b463b889e06d4be8))
   ;; def=FStar.FiniteSet.Base.fsti(242,2-243,66); use=FStar.FiniteSet.Base.fsti(242,2-243,66)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 @x0)
       (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 @x1))))
      ;; def=FStar.FiniteSet.Base.fsti(243,22-243,66); use=FStar.FiniteSet.Base.fsti(243,22-243,66)
      (=
       (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.insert @x0 @x2 @x1))
       (Prims.op_Addition (FStar.FiniteSet.Base.cardinality @x0 @x1) (BoxInt 1))))
     :pattern ((FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.insert @x0 @x2 @x1)))
     :qid l_quant_interp_8fc0fcbd8f5ae9f9d6385011a323af20)))
  :named l_quant_interp_8fc0fcbd8f5ae9f9d6385011a323af20))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
; typing_Tm_abs_1f02c590bfc80868a684ab72753df827
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(242,32-243,66); use=FStar.FiniteSet.Base.fsti(242,32-243,66)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_1f02c590bfc80868a684ab72753df827 @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_1f02c590bfc80868a684ab72753df827 @x0 @x1))
    :qid typing_Tm_abs_1f02c590bfc80868a684ab72753df827))
  :named typing_Tm_abs_1f02c590bfc80868a684ab72753df827))
; typing_Tm_abs_4b9cb388d2197913b463b889e06d4be8
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_4b9cb388d2197913b463b889e06d4be8 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_4b9cb388d2197913b463b889e06d4be8))
; typing_Tm_abs_956e72d74d1562cfe92f3dedd54f3369
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(242,32-243,66); use=FStar.FiniteSet.Base.fsti(242,32-243,66)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_956e72d74d1562cfe92f3dedd54f3369 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_956e72d74d1562cfe92f3dedd54f3369 @x0))
    :qid typing_Tm_abs_956e72d74d1562cfe92f3dedd54f3369))
  :named typing_Tm_abs_956e72d74d1562cfe92f3dedd54f3369))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; s: set a -> Prims.GTot nat
(declare-fun Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 (Term) Term)
; kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@x0 Term))
   (! (HasType (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x2)))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named FStar.FiniteSet.Base_pre_typing_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
; interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x1))
     ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
     (forall ((@x2 Term))
      (! (implies (HasType @x2 (FStar.FiniteSet.Base.set @x1)) (HasType (ApplyTT @x0 @x2) Prims.nat))
       :pattern ((ApplyTT @x0 @x2))
       :qid FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x1)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
(declare-fun Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 (Term) Term)
; typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(68,2-68,28); use=FStar.FiniteSet.Base.fst(68,2-68,28)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x0)
     (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0))
    :pattern ((Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x0))
    :qid typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
  :named typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
; interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(68,2-68,28); use=FStar.FiniteSet.Base.fst(68,2-68,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x1) @x0)
     (FStar.List.Tot.Base.length U_zero @x1 (FStar.FiniteSet.Base.set_as_list @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x1) @x0))
    :qid interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
  :named interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.FiniteSet.Base.cardinality@tok))
  :named @kick_partial_app_583621cd1cf3ee83dc07a560ed54e3d3))
(declare-fun Tm_refine_c69bd5bb7e16d3c468add6caf0596524 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(246,2-252,5); use=FStar.FiniteSet.Base.fst(246,2-252,5)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c69bd5bb7e16d3c468add6caf0596524 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c69bd5bb7e16d3c468add6caf0596524 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c69bd5bb7e16d3c468add6caf0596524))
  :named refinement_kinding_Tm_refine_c69bd5bb7e16d3c468add6caf0596524))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(246,2-252,5); use=FStar.FiniteSet.Base.fst(246,2-252,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c69bd5bb7e16d3c468add6caf0596524 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(246,2-252,5); use=FStar.FiniteSet.Base.fst(246,2-252,5)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.FiniteSet.Base.set @x2))
          (HasType @x4 @x2)
          (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x2 @x4 @x3))))
         ;; def=FStar.FiniteSet.Base.fst(246,68-246,112); use=FStar.FiniteSet.Base.fst(246,2-252,5)
         (=
          (FStar.FiniteSet.Base.cardinality @x2 (FStar.FiniteSet.Base.insert @x2 @x4 @x3))
          (Prims.op_Addition (FStar.FiniteSet.Base.cardinality @x2 @x3) (BoxInt 1))))
        :qid refinement_interpretation_Tm_refine_c69bd5bb7e16d3c468add6caf0596524.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c69bd5bb7e16d3c468add6caf0596524 @x2)))
    :qid refinement_interpretation_Tm_refine_c69bd5bb7e16d3c468add6caf0596524))
  :named refinement_interpretation_Tm_refine_c69bd5bb7e16d3c468add6caf0596524))
; haseq for Tm_refine_c69bd5bb7e16d3c468add6caf0596524
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(246,2-252,5); use=FStar.FiniteSet.Base.fst(246,2-252,5)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c69bd5bb7e16d3c468add6caf0596524 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c69bd5bb7e16d3c468add6caf0596524 @x0))))
    :qid haseqTm_refine_c69bd5bb7e16d3c468add6caf0596524))
  :named haseqTm_refine_c69bd5bb7e16d3c468add6caf0596524))
; x: eqtype   -> squash (forall (s: set x) (x: x).           op_Negation (mem x s) ==> cardinality (insert x s) = cardinality s + 1)
(declare-fun Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36 () Term)
; kinding_Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(246,23-246,29); use=FStar.FiniteSet.Base.fst(246,2-252,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36))
; interpretation_Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(246,23-246,29); use=FStar.FiniteSet.Base.fst(246,2-252,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36)
     (and
      ;; def=FStar.FiniteSet.Base.fst(246,23-246,29); use=FStar.FiniteSet.Base.fst(246,2-252,5)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_c69bd5bb7e16d3c468add6caf0596524 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36))
(declare-fun Tm_refine_47ab5525ec7a11ba812dac58ae8a264c () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_47ab5525ec7a11ba812dac58ae8a264c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_47ab5525ec7a11ba812dac58ae8a264c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(246,2-252,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_47ab5525ec7a11ba812dac58ae8a264c)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(246,2-252,5)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.eqtype)
         ;; def=FStar.FiniteSet.Base.fst(246,2-252,5); use=FStar.FiniteSet.Base.fst(246,2-252,5)
         (forall ((@x3 Term) (@x4 Term))
          (! (implies
            (and
             (HasType @x3 (FStar.FiniteSet.Base.set @x2))
             (HasType @x4 @x2)
             (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x2 @x4 @x3))))
            ;; def=FStar.FiniteSet.Base.fst(246,68-246,112); use=FStar.FiniteSet.Base.fst(246,2-252,5)
            (=
             (FStar.FiniteSet.Base.cardinality @x2 (FStar.FiniteSet.Base.insert @x2 @x4 @x3))
             (Prims.op_Addition (FStar.FiniteSet.Base.cardinality @x2 @x3) (BoxInt 1))))
           :qid refinement_interpretation_Tm_refine_47ab5525ec7a11ba812dac58ae8a264c.2)))
        :qid refinement_interpretation_Tm_refine_47ab5525ec7a11ba812dac58ae8a264c.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_47ab5525ec7a11ba812dac58ae8a264c))
    :qid refinement_interpretation_Tm_refine_47ab5525ec7a11ba812dac58ae8a264c))
  :named refinement_interpretation_Tm_refine_47ab5525ec7a11ba812dac58ae8a264c))
; haseq for Tm_refine_47ab5525ec7a11ba812dac58ae8a264c
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_47ab5525ec7a11ba812dac58ae8a264c))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_47ab5525ec7a11ba812dac58ae8a264c))

; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.insert_nonmember_cardinality_fact ==> p pure_result) ==>
;     (forall (a: Prims.eqtype).
;         (* - Could not prove post-condition *)
;         forall (s: FStar.FiniteSet.Base.set a).
;           (* - Could not prove post-condition *)
;           forall (x: a).
;             (* - Could not prove post-condition *)
;             forall (_: Prims.squash (Prims.op_Negation (FStar.FiniteSet.Base.mem x s))).
;               (* - Could not prove post-condition *)
;               forall (pure_result: Prims.unit).
;                 (fun s ->
;                     FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list s)
;                     <:
;                     Prims.GTot Prims.nat) ==
;                 FStar.FiniteSet.Base.cardinality ==>
;                 (forall (any_result: Prims.list a).
;                     x :: FStar.FiniteSet.Base.set_as_list s == any_result ==>
;                     (forall (any_result: Prims.list a).
;                         FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.insert x s) ==
;                         any_result ==>
;                         FStar.FiniteSet.Base.list_nonrepeating (x ::
;                             FStar.FiniteSet.Base.set_as_list s) /\
;                         FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.insert
;                                   x
;                                   s)) /\
;                         (forall (x: a).
;                             FStar.List.Tot.Base.mem x (x :: FStar.FiniteSet.Base.set_as_list s) <==>
;                             FStar.List.Tot.Base.mem x
;                               (FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.insert x s))) /\
;                         (forall (pure_result: Prims.unit).
;                             FStar.List.Tot.Base.length (x :: FStar.FiniteSet.Base.set_as_list s) =
;                             FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.insert
;                                       x
;                                       s)) ==>
;                             FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.insert x s) =
;                             FStar.FiniteSet.Base.cardinality s + 1)))) /\
;     (forall (any_result:
;         (x: Prims.eqtype
;             -> Prims.squash (forall (s: FStar.FiniteSet.Base.set x) (x: x).
;                     Prims.op_Negation (FStar.FiniteSet.Base.mem x s) ==>
;                     FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.insert x s) =
;                     FStar.FiniteSet.Base.cardinality s + 1)))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype) (s: FStar.FiniteSet.Base.set x) (x: x).
;               Prims.op_Negation (FStar.FiniteSet.Base.mem x s) ==>
;               FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.insert x s) =
;               FStar.FiniteSet.Base.cardinality s + 1))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype) (s: FStar.FiniteSet.Base.set x) (x: x).
;               Prims.op_Negation (FStar.FiniteSet.Base.mem x s) ==>
;               FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.insert x s) =
;               FStar.FiniteSet.Base.cardinality s + 1)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let insert_nonmember_cardinality_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(246,2-252,5)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(245,8-245,43); use=FStar.FiniteSet.Base.fst(246,2-252,5)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(245,8-245,43); use=FStar.FiniteSet.Base.fst(246,2-252,5)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(245,8-245,43); use=FStar.FiniteSet.Base.fst(246,2-252,5)
                (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(246,2-252,5)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(246,2-252,5)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(246,2-252,5)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(246,2-252,5)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(246,2-252,5)
         (and
          ;; def=FStar.FiniteSet.Base.fst(246,2-252,5); use=FStar.FiniteSet.Base.fst(246,2-252,5)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.eqtype)
             ;; def=FStar.FiniteSet.Base.fst(246,2-252,5); use=FStar.FiniteSet.Base.fst(246,2-252,5)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (FStar.FiniteSet.Base.set @x2))
                ;; def=FStar.FiniteSet.Base.fst(246,2-252,5); use=FStar.FiniteSet.Base.fst(246,2-252,5)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 @x2)
                   ;; def=FStar.FiniteSet.Base.fst(248,4-252,5); use=FStar.FiniteSet.Base.fst(248,4-252,5)
                   (forall ((@x5 Term))
                    (! (implies
                      (HasType
                       @x5
                       (Prims.squash
                        (Prims.b2t (Prims.op_Negation (FStar.FiniteSet.Base.mem @x2 @x4 @x3)))))
                      ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(250,6-250,19)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 Prims.unit)
                          ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.FiniteSet.Base.fst(250,6-250,19)
                          (=
                           (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x2)
                           (ApplyTT FStar.FiniteSet.Base.cardinality@tok @x2)))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(249,12-252,5)
                         (forall ((@x7 Term))
                          (! (implies
                            (and
                             (HasType @x7 (Prims.list U_zero @x2))
                             ;; def=FStar.FiniteSet.Base.fst(227,77-251,83); use=FStar.FiniteSet.Base.fst(249,12-252,5)
                             (=
                              (Prims.Cons U_zero @x2 @x4 (FStar.FiniteSet.Base.set_as_list @x2 @x3))
                              @x7))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(249,12-252,5)
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType @x8 (Prims.list U_zero @x2))
                                ;; def=FStar.FiniteSet.Base.fst(227,90-251,110); use=FStar.FiniteSet.Base.fst(249,12-252,5)
                                (=
                                 (FStar.FiniteSet.Base.set_as_list
                                  @x2
                                  (FStar.FiniteSet.Base.insert @x2 @x4 @x3))
                                 @x8))
                               ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(251,6-251,60)
                               (and
                                ;; def=FStar.FiniteSet.Base.fst(228,18-228,38); use=FStar.FiniteSet.Base.fst(251,6-251,60)
                                (or
                                 label_3
                                 ;; def=FStar.FiniteSet.Base.fst(228,18-228,38); use=FStar.FiniteSet.Base.fst(251,6-251,60)
                                 (BoxBool_proj_0
                                  (FStar.FiniteSet.Base.list_nonrepeating
                                   @x2
                                   (Prims.Cons
                                    U_zero
                                    @x2
                                    @x4
                                    (FStar.FiniteSet.Base.set_as_list @x2 @x3)))))
                                ;; def=FStar.FiniteSet.Base.fst(228,42-228,62); use=FStar.FiniteSet.Base.fst(251,6-251,60)
                                (or
                                 label_4
                                 ;; def=FStar.FiniteSet.Base.fst(228,42-228,62); use=FStar.FiniteSet.Base.fst(251,6-251,60)
                                 (BoxBool_proj_0
                                  (FStar.FiniteSet.Base.list_nonrepeating
                                   @x2
                                   (FStar.FiniteSet.Base.set_as_list
                                    @x2
                                    (FStar.FiniteSet.Base.insert @x2 @x4 @x3)))))
                                ;; def=FStar.FiniteSet.Base.fst(228,66-228,108); use=FStar.FiniteSet.Base.fst(251,6-251,60)
                                (forall ((@x9 Term))
                                 (! (implies
                                   (HasType @x9 @x2)
                                   ;; def=FStar.FiniteSet.Base.fst(228,77-228,107); use=FStar.FiniteSet.Base.fst(251,6-251,60)
                                   (or
                                    label_5
                                    ;; def=FStar.FiniteSet.Base.fst(228,77-228,107); use=FStar.FiniteSet.Base.fst(251,6-251,60)
                                    (iff
                                     ;; def=FStar.FiniteSet.Base.fst(228,77-228,89); use=FStar.FiniteSet.Base.fst(251,6-251,60)
                                     (BoxBool_proj_0
                                      (FStar.List.Tot.Base.mem
                                       @x2
                                       @x9
                                       (Prims.Cons
                                        U_zero
                                        @x2
                                        @x4
                                        (FStar.FiniteSet.Base.set_as_list @x2 @x3))))
                                     ;; def=FStar.FiniteSet.Base.fst(228,95-228,107); use=FStar.FiniteSet.Base.fst(251,6-251,60)
                                     (BoxBool_proj_0
                                      (FStar.List.Tot.Base.mem
                                       @x2
                                       @x9
                                       (FStar.FiniteSet.Base.set_as_list
                                        @x2
                                        (FStar.FiniteSet.Base.insert @x2 @x4 @x3)))))))
                                  :qid @query.10))
                                ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(251,6-251,60)
                                (forall ((@x9 Term))
                                 (! (implies
                                   (and
                                    (HasType @x9 Prims.unit)
                                    ;; def=FStar.FiniteSet.Base.fst(229,18-229,47); use=FStar.FiniteSet.Base.fst(251,6-251,60)
                                    (=
                                     (FStar.List.Tot.Base.length
                                      U_zero
                                      @x2
                                      (Prims.Cons
                                       U_zero
                                       @x2
                                       @x4
                                       (FStar.FiniteSet.Base.set_as_list @x2 @x3)))
                                     (FStar.List.Tot.Base.length
                                      U_zero
                                      @x2
                                      (FStar.FiniteSet.Base.set_as_list
                                       @x2
                                       (FStar.FiniteSet.Base.insert @x2 @x4 @x3)))))
                                   ;; def=FStar.FiniteSet.Base.fst(248,32-248,76); use=FStar.FiniteSet.Base.fst(251,6-251,110)
                                   (or
                                    label_6
                                    ;; def=FStar.FiniteSet.Base.fst(248,32-248,76); use=FStar.FiniteSet.Base.fst(251,6-251,110)
                                    (=
                                     (FStar.FiniteSet.Base.cardinality
                                      @x2
                                      (FStar.FiniteSet.Base.insert @x2 @x4 @x3))
                                     (Prims.op_Addition
                                      (FStar.FiniteSet.Base.cardinality @x2 @x3)
                                      (BoxInt 1)))))
                                  :qid @query.11))))
                              :qid @query.9)))
                           :qid @query.8)))
                        :qid @query.7)))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(246,2-252,5)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Tm_arrow_fb66eba6f259631cedbc14c81f2c0c36)
             ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(246,2-252,5)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Tm_refine_47ab5525ec7a11ba812dac58ae8a264c)
                ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(246,2-252,5)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 Tm_refine_47ab5525ec7a11ba812dac58ae8a264c)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(246,2-252,5)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(246,2-252,5)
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FiniteSet.Base.insert_nonmember_cardinality_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.union (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.union_contains_fact (Dummy_sort) Term)
(declare-fun Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c (Term Term) Term)
(declare-fun Tm_abs_3e350befd8a9204a46e0b07217193a66 (Term Term Term) Term)
(declare-fun Tm_abs_995c6ef40612f845137b6adef9a5d429 (Term) Term)
(declare-fun Tm_abs_9e103e1a1c7618d97cea7622fc181e64 () Term)
(declare-fun Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad (Term Term Term) Term)
; Equation for FStar.FiniteSet.Base.union_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
     (FStar.FiniteSet.Base.union_contains_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_9e103e1a1c7618d97cea7622fc181e64))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
      (FStar.FiniteSet.Base.union_contains_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.union_contains_fact))
  :named defn_equation_FStar.FiniteSet.Base.union_contains_fact))
; Equation for FStar.FiniteSet.Base.union
;;; Fact-ids: Name FStar.FiniteSet.Base.union; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(104,4-104,9); use=FStar.FiniteSet.Base.fst(104,4-104,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.union @x0 @x1 @x2)
     (FStar.FiniteSet.Base.intro_set
      @x0
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       U_zero
       @x0
       (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
       (Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad @x0 @x1 @x2))
      (FStar.Ghost.hide
       U_zero
       (Prims.list U_zero @x0)
       (FStar.FiniteSet.Base.union_lists
        @x0
        (FStar.FiniteSet.Base.set_as_list @x0 @x1)
        (FStar.FiniteSet.Base.set_as_list @x0 @x2)))))
    :pattern ((FStar.FiniteSet.Base.union @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.union))
  :named equation_FStar.FiniteSet.Base.union))
; Equation for FStar.FiniteSet.Base.union_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
      (FStar.FiniteSet.Base.union_contains_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(251,2-252,49); use=FStar.FiniteSet.Base.fsti(251,2-252,49)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         (HasType @x4 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(252,4-252,49); use=FStar.FiniteSet.Base.fsti(252,4-252,49)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(252,4-252,23); use=FStar.FiniteSet.Base.fsti(252,4-252,23)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
         ;; def=FStar.FiniteSet.Base.fsti(252,29-252,49); use=FStar.FiniteSet.Base.fsti(252,29-252,49)
         (or
          ;; def=FStar.FiniteSet.Base.fsti(252,29-252,37); use=FStar.FiniteSet.Base.fsti(252,29-252,37)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2))
          ;; def=FStar.FiniteSet.Base.fsti(252,41-252,49); use=FStar.FiniteSet.Base.fsti(252,41-252,49)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3)))))
       :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.union_contains_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
      (FStar.FiniteSet.Base.union_contains_fact @u0))
    :qid equation_FStar.FiniteSet.Base.union_contains_fact))
  :named equation_FStar.FiniteSet.Base.union_contains_fact))
; interpretation_Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,45-252,49); use=FStar.FiniteSet.Base.fsti(251,45-252,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_3e350befd8a9204a46e0b07217193a66 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c @x1 @x2) @x0))
    :qid interpretation_Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c))
  :named interpretation_Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c))
; interpretation_Tm_abs_3e350befd8a9204a46e0b07217193a66
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,45-252,49); use=FStar.FiniteSet.Base.fsti(251,45-252,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_3e350befd8a9204a46e0b07217193a66 @x1 @x2 @x3) @x0)
     (Prims.l_iff
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
      (Prims.l_or
       (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
       (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x3)))))
    :pattern ((ApplyTT (Tm_abs_3e350befd8a9204a46e0b07217193a66 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_3e350befd8a9204a46e0b07217193a66))
  :named interpretation_Tm_abs_3e350befd8a9204a46e0b07217193a66))
; interpretation_Tm_abs_995c6ef40612f845137b6adef9a5d429
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,33-252,49); use=FStar.FiniteSet.Base.fsti(251,33-252,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_995c6ef40612f845137b6adef9a5d429 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_995c6ef40612f845137b6adef9a5d429 @x1) @x0))
    :qid interpretation_Tm_abs_995c6ef40612f845137b6adef9a5d429))
  :named interpretation_Tm_abs_995c6ef40612f845137b6adef9a5d429))
; interpretation_Tm_abs_9e103e1a1c7618d97cea7622fc181e64
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,21-252,49); use=FStar.FiniteSet.Base.fsti(251,21-252,49)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_9e103e1a1c7618d97cea7622fc181e64 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_995c6ef40612f845137b6adef9a5d429 @x0)))
    :pattern ((ApplyTT Tm_abs_9e103e1a1c7618d97cea7622fc181e64 @x0))
    :qid interpretation_Tm_abs_9e103e1a1c7618d97cea7622fc181e64))
  :named interpretation_Tm_abs_9e103e1a1c7618d97cea7622fc181e64))
; interpretation_Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad
;;; Fact-ids: Name FStar.FiniteSet.Base.union; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(105,32-105,44); use=FStar.FiniteSet.Base.fst(105,32-105,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad @x1 @x2 @x3) @x0)
     (Prims.op_BarBar (ApplyTT @x2 @x0) (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad))
  :named interpretation_Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_9e103e1a1c7618d97cea7622fc181e64))
   ;; def=FStar.FiniteSet.Base.fsti(251,2-252,49); use=FStar.FiniteSet.Base.fsti(251,2-252,49)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       (HasType @x3 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(252,4-252,49); use=FStar.FiniteSet.Base.fsti(252,4-252,49)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(252,4-252,23); use=FStar.FiniteSet.Base.fsti(252,4-252,23)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.union @x0 @x1 @x2)))
       ;; def=FStar.FiniteSet.Base.fsti(252,29-252,49); use=FStar.FiniteSet.Base.fsti(252,29-252,49)
       (or
        ;; def=FStar.FiniteSet.Base.fsti(252,29-252,37); use=FStar.FiniteSet.Base.fsti(252,29-252,37)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(252,41-252,49); use=FStar.FiniteSet.Base.fsti(252,41-252,49)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))))
     :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.union @x0 @x1 @x2)))
     :qid l_quant_interp_a9800bec51f3d1d750c19d27cdcc966e)))
  :named l_quant_interp_a9800bec51f3d1d750c19d27cdcc966e))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(104,4-104,9); use=FStar.FiniteSet.Base.fst(104,4-104,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.FiniteSet.Base.set @x0))
      (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.union @x0 @x1 @x2) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.union @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.union))
  :named typing_FStar.FiniteSet.Base.union))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_contains_fact))
  :named typing_FStar.FiniteSet.Base.union_contains_fact))
; typing_Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,45-252,49); use=FStar.FiniteSet.Base.fsti(251,45-252,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c @x0 @x1))
    :qid typing_Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c))
  :named typing_Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c))
; typing_Tm_abs_3e350befd8a9204a46e0b07217193a66
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,45-252,49); use=FStar.FiniteSet.Base.fsti(251,45-252,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_3e350befd8a9204a46e0b07217193a66 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_3e350befd8a9204a46e0b07217193a66 @x0 @x1 @x2))
    :qid typing_Tm_abs_3e350befd8a9204a46e0b07217193a66))
  :named typing_Tm_abs_3e350befd8a9204a46e0b07217193a66))
; typing_Tm_abs_995c6ef40612f845137b6adef9a5d429
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,33-252,49); use=FStar.FiniteSet.Base.fsti(251,33-252,49)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_995c6ef40612f845137b6adef9a5d429 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_995c6ef40612f845137b6adef9a5d429 @x0))
    :qid typing_Tm_abs_995c6ef40612f845137b6adef9a5d429))
  :named typing_Tm_abs_995c6ef40612f845137b6adef9a5d429))
; typing_Tm_abs_9e103e1a1c7618d97cea7622fc181e64
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_9e103e1a1c7618d97cea7622fc181e64 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_9e103e1a1c7618d97cea7622fc181e64))
; typing_Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad
;;; Fact-ids: Name FStar.FiniteSet.Base.union; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(105,32-105,44); use=FStar.FiniteSet.Base.fst(105,32-105,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad @x0 @x1 @x2)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad @x0 @x1 @x2))
    :qid typing_Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad))
  :named typing_Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.FiniteSet.Base.union_contains_fact ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union_contains_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(256,2-256,4)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(255,8-255,29); use=FStar.FiniteSet.Base.fst(256,2-256,4)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(255,8-255,29); use=FStar.FiniteSet.Base.fst(256,2-256,4)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(255,8-255,29); use=FStar.FiniteSet.Base.fst(256,2-256,4)
                (FStar.FiniteSet.Base.union_contains_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(256,2-256,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(256,2-256,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(256,2-256,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(256,2-256,4)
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

; QUERY ID: (FStar.FiniteSet.Base.union_contains_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact (Dummy_sort) Term)
(declare-fun Tm_abs_08bd0c776cec09af16e0aaa14997c49c (Term Term) Term)
(declare-fun Tm_abs_44ceaa160d9591ed9fab79772911965c (Term) Term)
(declare-fun Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff () Term)
(declare-fun Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e (Term Term Term) Term)
; Equation for FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
     (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
      (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
  :named defn_equation_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
; Equation for FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
      (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(260,2-261,36); use=FStar.FiniteSet.Base.fsti(260,2-261,36)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         (HasType @x4 @x1)
         ;; def=FStar.FiniteSet.Base.fsti(261,4-261,12); use=FStar.FiniteSet.Base.fsti(261,4-261,12)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2)))
        ;; def=FStar.FiniteSet.Base.fsti(261,17-261,36); use=FStar.FiniteSet.Base.fsti(261,17-261,36)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.union @x1 @x2 @x3))))
       :pattern ((FStar.FiniteSet.Base.union @x1 @x2 @x3) (FStar.FiniteSet.Base.mem @x1 @x4 @x2))
       :qid equation_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
      (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0))
    :qid equation_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
  :named equation_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
; interpretation_Tm_abs_08bd0c776cec09af16e0aaa14997c49c
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,45-261,36); use=FStar.FiniteSet.Base.fsti(260,45-261,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_08bd0c776cec09af16e0aaa14997c49c @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_08bd0c776cec09af16e0aaa14997c49c @x1 @x2) @x0))
    :qid interpretation_Tm_abs_08bd0c776cec09af16e0aaa14997c49c))
  :named interpretation_Tm_abs_08bd0c776cec09af16e0aaa14997c49c))
; interpretation_Tm_abs_44ceaa160d9591ed9fab79772911965c
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,33-261,36); use=FStar.FiniteSet.Base.fsti(260,33-261,36)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_44ceaa160d9591ed9fab79772911965c @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_08bd0c776cec09af16e0aaa14997c49c @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_44ceaa160d9591ed9fab79772911965c @x1) @x0))
    :qid interpretation_Tm_abs_44ceaa160d9591ed9fab79772911965c))
  :named interpretation_Tm_abs_44ceaa160d9591ed9fab79772911965c))
; interpretation_Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,21-261,36); use=FStar.FiniteSet.Base.fsti(260,21-261,36)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_44ceaa160d9591ed9fab79772911965c @x0)))
    :pattern ((ApplyTT Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff @x0))
    :qid interpretation_Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff))
  :named interpretation_Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff))
; interpretation_Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,45-261,36); use=FStar.FiniteSet.Base.fsti(260,45-261,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.union @x1 @x2 @x3)))))
    :pattern ((ApplyTT (Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e))
  :named interpretation_Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff))
   ;; def=FStar.FiniteSet.Base.fsti(260,2-261,36); use=FStar.FiniteSet.Base.fsti(260,2-261,36)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       (HasType @x3 @x0)
       ;; def=FStar.FiniteSet.Base.fsti(261,4-261,12); use=FStar.FiniteSet.Base.fsti(261,4-261,12)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
      ;; def=FStar.FiniteSet.Base.fsti(261,17-261,36); use=FStar.FiniteSet.Base.fsti(261,17-261,36)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.union @x0 @x1 @x2))))
     :pattern ((FStar.FiniteSet.Base.union @x0 @x1 @x2) (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
     :qid l_quant_interp_5c4c8f4e8574ee001cf8fcbe9e8c1cb7)))
  :named l_quant_interp_5c4c8f4e8574ee001cf8fcbe9e8c1cb7))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
  :named typing_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
; typing_Tm_abs_08bd0c776cec09af16e0aaa14997c49c
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,45-261,36); use=FStar.FiniteSet.Base.fsti(260,45-261,36)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_08bd0c776cec09af16e0aaa14997c49c @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_08bd0c776cec09af16e0aaa14997c49c @x0 @x1))
    :qid typing_Tm_abs_08bd0c776cec09af16e0aaa14997c49c))
  :named typing_Tm_abs_08bd0c776cec09af16e0aaa14997c49c))
; typing_Tm_abs_44ceaa160d9591ed9fab79772911965c
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,33-261,36); use=FStar.FiniteSet.Base.fsti(260,33-261,36)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_44ceaa160d9591ed9fab79772911965c @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_44ceaa160d9591ed9fab79772911965c @x0))
    :qid typing_Tm_abs_44ceaa160d9591ed9fab79772911965c))
  :named typing_Tm_abs_44ceaa160d9591ed9fab79772911965c))
; typing_Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff))
; typing_Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,45-261,36); use=FStar.FiniteSet.Base.fsti(260,45-261,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e @x0 @x1 @x2))
    :qid typing_Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e))
  :named typing_Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union_contains_element_from_first_argument_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(260,2-260,4)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(259,8-259,57); use=FStar.FiniteSet.Base.fst(260,2-260,4)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(259,8-259,57); use=FStar.FiniteSet.Base.fst(260,2-260,4)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(259,8-259,57); use=FStar.FiniteSet.Base.fst(260,2-260,4)
                (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(260,2-260,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(260,2-260,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(260,2-260,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(260,2-260,4)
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

; QUERY ID: (FStar.FiniteSet.Base.union_contains_element_from_first_argument_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact (Dummy_sort) Term)
(declare-fun Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe (Term) Term)
(declare-fun Tm_abs_70eb6ffd8ecde383b5510ac772258112 (Term Term) Term)
(declare-fun Tm_abs_75e468fe3e835ccbd205b7b44045c8fd () Term)
(declare-fun Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da (Term Term Term) Term)
; Equation for FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
     (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_75e468fe3e835ccbd205b7b44045c8fd))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
      (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact))
  :named defn_equation_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact))
; Equation for FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
      (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(269,2-270,36); use=FStar.FiniteSet.Base.fsti(269,2-270,36)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         (HasType @x4 @x1)
         ;; def=FStar.FiniteSet.Base.fsti(270,4-270,12); use=FStar.FiniteSet.Base.fsti(270,4-270,12)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3)))
        ;; def=FStar.FiniteSet.Base.fsti(270,17-270,36); use=FStar.FiniteSet.Base.fsti(270,17-270,36)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.union @x1 @x2 @x3))))
       :pattern ((FStar.FiniteSet.Base.union @x1 @x2 @x3) (FStar.FiniteSet.Base.mem @x1 @x4 @x3))
       :qid equation_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
      (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact @u0))
    :qid equation_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact))
  :named equation_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact))
; interpretation_Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,33-270,36); use=FStar.FiniteSet.Base.fsti(269,33-270,36)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_70eb6ffd8ecde383b5510ac772258112 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe @x1) @x0))
    :qid interpretation_Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe))
  :named interpretation_Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe))
; interpretation_Tm_abs_70eb6ffd8ecde383b5510ac772258112
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,45-270,36); use=FStar.FiniteSet.Base.fsti(269,45-270,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_70eb6ffd8ecde383b5510ac772258112 @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da @x1 @x0 @x2)))
    :pattern ((ApplyTT (Tm_abs_70eb6ffd8ecde383b5510ac772258112 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_70eb6ffd8ecde383b5510ac772258112))
  :named interpretation_Tm_abs_70eb6ffd8ecde383b5510ac772258112))
; interpretation_Tm_abs_75e468fe3e835ccbd205b7b44045c8fd
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,21-270,36); use=FStar.FiniteSet.Base.fsti(269,21-270,36)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_75e468fe3e835ccbd205b7b44045c8fd @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe @x0)))
    :pattern ((ApplyTT Tm_abs_75e468fe3e835ccbd205b7b44045c8fd @x0))
    :qid interpretation_Tm_abs_75e468fe3e835ccbd205b7b44045c8fd))
  :named interpretation_Tm_abs_75e468fe3e835ccbd205b7b44045c8fd))
; interpretation_Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,45-270,36); use=FStar.FiniteSet.Base.fsti(269,45-270,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.union @x1 @x3 @x2)))))
    :pattern ((ApplyTT (Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da))
  :named interpretation_Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_75e468fe3e835ccbd205b7b44045c8fd))
   ;; def=FStar.FiniteSet.Base.fsti(269,2-270,36); use=FStar.FiniteSet.Base.fsti(269,2-270,36)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       (HasType @x3 @x0)
       ;; def=FStar.FiniteSet.Base.fsti(270,4-270,12); use=FStar.FiniteSet.Base.fsti(270,4-270,12)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))
      ;; def=FStar.FiniteSet.Base.fsti(270,17-270,36); use=FStar.FiniteSet.Base.fsti(270,17-270,36)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.union @x0 @x1 @x2))))
     :pattern ((FStar.FiniteSet.Base.union @x0 @x1 @x2) (FStar.FiniteSet.Base.mem @x0 @x3 @x2))
     :qid l_quant_interp_608a4b22bd6700aa5245849dba0af100)))
  :named l_quant_interp_608a4b22bd6700aa5245849dba0af100))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact @u0)
     Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact))
  :named typing_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact))
; typing_Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,33-270,36); use=FStar.FiniteSet.Base.fsti(269,33-270,36)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe @x0))
    :qid typing_Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe))
  :named typing_Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe))
; typing_Tm_abs_70eb6ffd8ecde383b5510ac772258112
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,45-270,36); use=FStar.FiniteSet.Base.fsti(269,45-270,36)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_70eb6ffd8ecde383b5510ac772258112 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_70eb6ffd8ecde383b5510ac772258112 @x0 @x1))
    :qid typing_Tm_abs_70eb6ffd8ecde383b5510ac772258112))
  :named typing_Tm_abs_70eb6ffd8ecde383b5510ac772258112))
; typing_Tm_abs_75e468fe3e835ccbd205b7b44045c8fd
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_75e468fe3e835ccbd205b7b44045c8fd Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_75e468fe3e835ccbd205b7b44045c8fd))
; typing_Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,45-270,36); use=FStar.FiniteSet.Base.fsti(269,45-270,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da @x0 @x1 @x2))
    :qid typing_Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da))
  :named typing_Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union_contains_element_from_second_argument_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(264,2-264,4)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(263,8-263,58); use=FStar.FiniteSet.Base.fst(264,2-264,4)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(263,8-263,58); use=FStar.FiniteSet.Base.fst(264,2-264,4)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(263,8-263,58); use=FStar.FiniteSet.Base.fst(264,2-264,4)
                (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(264,2-264,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(264,2-264,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(264,2-264,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(264,2-264,4)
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

; QUERY ID: (FStar.FiniteSet.Base.union_contains_element_from_second_argument_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.difference (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.disjoint (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.union_of_disjoint_fact (Dummy_sort) Term)
(declare-fun Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9 (Term Term) Term)
(declare-fun Tm_abs_6e21d3d883ff5cb65a4413ea26374f45 (Term) Term)
(declare-fun Tm_abs_98e2961b35625abb3a0e9132b1ce5db1 () Term)
(declare-fun Tm_abs_cba5802f7f515da5b03a10290687995d (Term Term Term) Term)
(declare-fun Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd (Term Term Term) Term)
; Equation for FStar.FiniteSet.Base.disjoint
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(151,4-151,12); use=FStar.FiniteSet.Base.fst(151,4-151,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.disjoint @x0 @x1 @x2)
     (Prims.l_Forall U_zero @x0 (Tm_abs_cba5802f7f515da5b03a10290687995d @x0 @x1 @x2)))
    :pattern ((FStar.FiniteSet.Base.disjoint @x0 @x1 @x2))
    :qid defn_equation_FStar.FiniteSet.Base.disjoint))
  :named defn_equation_FStar.FiniteSet.Base.disjoint))
; Equation for FStar.FiniteSet.Base.union_of_disjoint_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
     (FStar.FiniteSet.Base.union_of_disjoint_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_98e2961b35625abb3a0e9132b1ce5db1))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
      (FStar.FiniteSet.Base.union_of_disjoint_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.union_of_disjoint_fact))
  :named defn_equation_FStar.FiniteSet.Base.union_of_disjoint_fact))
; Equation for FStar.FiniteSet.Base.difference
;;; Fact-ids: Name FStar.FiniteSet.Base.difference; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(130,4-130,14); use=FStar.FiniteSet.Base.fst(130,4-130,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.difference @x0 @x1 @x2)
     (FStar.FiniteSet.Base.intro_set
      @x0
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       U_zero
       @x0
       (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
       (Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd @x0 @x1 @x2))
      (FStar.Ghost.hide
       U_zero
       (Prims.list U_zero @x0)
       (FStar.FiniteSet.Base.difference_lists
        @x0
        (FStar.FiniteSet.Base.set_as_list @x0 @x1)
        (FStar.FiniteSet.Base.set_as_list @x0 @x2)))))
    :pattern ((FStar.FiniteSet.Base.difference @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.difference))
  :named equation_FStar.FiniteSet.Base.difference))
; Equation for FStar.FiniteSet.Base.disjoint
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(151,4-151,12); use=FStar.FiniteSet.Base.fst(151,4-151,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.FiniteSet.Base.disjoint @x0 @x1 @x2))
     ;; def=FStar.FiniteSet.Base.fst(152,2-152,30); use=FStar.FiniteSet.Base.fst(152,2-152,30)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x0)
        (not (BoxBool_proj_0 (Prims.op_AmpAmp (ApplyTT @x1 @x3) (ApplyTT @x2 @x3)))))
       :qid equation_FStar.FiniteSet.Base.disjoint.1)))
    :pattern ((FStar.FiniteSet.Base.disjoint @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.disjoint))
  :named equation_FStar.FiniteSet.Base.disjoint))
; Equation for FStar.FiniteSet.Base.union_of_disjoint_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
      (FStar.FiniteSet.Base.union_of_disjoint_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(280,2-281,93); use=FStar.FiniteSet.Base.fsti(280,2-281,93)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         ;; def=FStar.FiniteSet.Base.fsti(281,4-281,18); use=FStar.FiniteSet.Base.fsti(281,4-281,18)
         (Valid
          ;; def=FStar.FiniteSet.Base.fsti(281,4-281,18); use=FStar.FiniteSet.Base.fsti(281,4-281,18)
          (FStar.FiniteSet.Base.disjoint @x1 @x2 @x3)))
        ;; def=FStar.FiniteSet.Base.fsti(281,23-281,93); use=FStar.FiniteSet.Base.fsti(281,23-281,93)
        (and
         ;; def=FStar.FiniteSet.Base.fsti(281,23-281,56); use=FStar.FiniteSet.Base.fsti(281,23-281,56)
         (= (FStar.FiniteSet.Base.difference @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x3) @x2) @x3)
         ;; def=FStar.FiniteSet.Base.fsti(281,60-281,93); use=FStar.FiniteSet.Base.fsti(281,60-281,93)
         (= (FStar.FiniteSet.Base.difference @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x3) @x3) @x2)))
       :pattern ((FStar.FiniteSet.Base.union @x1 @x2 @x3))
       :qid equation_FStar.FiniteSet.Base.union_of_disjoint_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
      (FStar.FiniteSet.Base.union_of_disjoint_fact @u0))
    :qid equation_FStar.FiniteSet.Base.union_of_disjoint_fact))
  :named equation_FStar.FiniteSet.Base.union_of_disjoint_fact))
; interpretation_Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(280,33-281,93); use=FStar.FiniteSet.Base.fsti(280,33-281,93)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9 @x1 @x2) @x0)
     (Prims.l_imp
      (FStar.FiniteSet.Base.disjoint @x1 @x2 @x0)
      (Prims.l_and
       (Prims.eq2
        U_zero
        (FStar.FiniteSet.Base.set @x1)
        (FStar.FiniteSet.Base.difference @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x0) @x2)
        @x0)
       (Prims.eq2
        U_zero
        (FStar.FiniteSet.Base.set @x1)
        (FStar.FiniteSet.Base.difference @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x0) @x0)
        @x2))))
    :pattern ((ApplyTT (Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9))
  :named interpretation_Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9))
; interpretation_Tm_abs_6e21d3d883ff5cb65a4413ea26374f45
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(280,33-281,93); use=FStar.FiniteSet.Base.fsti(280,33-281,93)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_6e21d3d883ff5cb65a4413ea26374f45 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_6e21d3d883ff5cb65a4413ea26374f45 @x1) @x0))
    :qid interpretation_Tm_abs_6e21d3d883ff5cb65a4413ea26374f45))
  :named interpretation_Tm_abs_6e21d3d883ff5cb65a4413ea26374f45))
; interpretation_Tm_abs_98e2961b35625abb3a0e9132b1ce5db1
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(280,21-281,93); use=FStar.FiniteSet.Base.fsti(280,21-281,93)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_98e2961b35625abb3a0e9132b1ce5db1 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_6e21d3d883ff5cb65a4413ea26374f45 @x0)))
    :pattern ((ApplyTT Tm_abs_98e2961b35625abb3a0e9132b1ce5db1 @x0))
    :qid interpretation_Tm_abs_98e2961b35625abb3a0e9132b1ce5db1))
  :named interpretation_Tm_abs_98e2961b35625abb3a0e9132b1ce5db1))
; interpretation_Tm_abs_cba5802f7f515da5b03a10290687995d
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(152,2-152,30); use=FStar.FiniteSet.Base.fst(152,2-152,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_cba5802f7f515da5b03a10290687995d @x1 @x2 @x3) @x0)
     (Prims.b2t (Prims.op_Negation (Prims.op_AmpAmp (ApplyTT @x2 @x0) (ApplyTT @x3 @x0)))))
    :pattern ((ApplyTT (Tm_abs_cba5802f7f515da5b03a10290687995d @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_cba5802f7f515da5b03a10290687995d))
  :named interpretation_Tm_abs_cba5802f7f515da5b03a10290687995d))
; interpretation_Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd
;;; Fact-ids: Name FStar.FiniteSet.Base.difference; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(131,32-131,50); use=FStar.FiniteSet.Base.fst(131,32-131,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd @x1 @x2 @x3) @x0)
     (Prims.op_AmpAmp (ApplyTT @x2 @x0) (Prims.op_Negation (ApplyTT @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd))
  :named interpretation_Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(152,2-152,30); use=FStar.FiniteSet.Base.fst(152,2-152,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_cba5802f7f515da5b03a10290687995d @x0 @x1 @x2)))
     ;; def=FStar.FiniteSet.Base.fst(152,2-152,30); use=FStar.FiniteSet.Base.fst(152,2-152,30)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x0)
        (not (BoxBool_proj_0 (Prims.op_AmpAmp (ApplyTT @x1 @x3) (ApplyTT @x2 @x3)))))
       :qid l_quant_interp_df70c0f41d1dae6304a616da47091922.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_cba5802f7f515da5b03a10290687995d @x0 @x1 @x2))))
    :qid l_quant_interp_df70c0f41d1dae6304a616da47091922))
  :named l_quant_interp_df70c0f41d1dae6304a616da47091922))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_98e2961b35625abb3a0e9132b1ce5db1))
   ;; def=FStar.FiniteSet.Base.fsti(280,2-281,93); use=FStar.FiniteSet.Base.fsti(280,2-281,93)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       ;; def=FStar.FiniteSet.Base.fsti(281,4-281,18); use=FStar.FiniteSet.Base.fsti(281,4-281,18)
       (Valid
        ;; def=FStar.FiniteSet.Base.fsti(281,4-281,18); use=FStar.FiniteSet.Base.fsti(281,4-281,18)
        (FStar.FiniteSet.Base.disjoint @x0 @x1 @x2)))
      ;; def=FStar.FiniteSet.Base.fsti(281,23-281,93); use=FStar.FiniteSet.Base.fsti(281,23-281,93)
      (and
       ;; def=FStar.FiniteSet.Base.fsti(281,23-281,56); use=FStar.FiniteSet.Base.fsti(281,23-281,56)
       (= (FStar.FiniteSet.Base.difference @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2) @x1) @x2)
       ;; def=FStar.FiniteSet.Base.fsti(281,60-281,93); use=FStar.FiniteSet.Base.fsti(281,60-281,93)
       (= (FStar.FiniteSet.Base.difference @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2) @x2) @x1)))
     :pattern ((FStar.FiniteSet.Base.union @x0 @x1 @x2))
     :qid l_quant_interp_ec1fc04747b34c4b12129ff47308bfd4)))
  :named l_quant_interp_ec1fc04747b34c4b12129ff47308bfd4))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.difference; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(130,4-130,14); use=FStar.FiniteSet.Base.fst(130,4-130,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.FiniteSet.Base.set @x0))
      (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.difference @x0 @x1 @x2) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.difference @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.difference))
  :named typing_FStar.FiniteSet.Base.difference))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(151,4-151,12); use=FStar.FiniteSet.Base.fst(151,4-151,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.FiniteSet.Base.set @x0))
      (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.disjoint @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.FiniteSet.Base.disjoint @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.disjoint))
  :named typing_FStar.FiniteSet.Base.disjoint))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_of_disjoint_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_of_disjoint_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_of_disjoint_fact))
  :named typing_FStar.FiniteSet.Base.union_of_disjoint_fact))
; typing_Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(280,33-281,93); use=FStar.FiniteSet.Base.fsti(280,33-281,93)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9 @x0 @x1))
    :qid typing_Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9))
  :named typing_Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9))
; typing_Tm_abs_6e21d3d883ff5cb65a4413ea26374f45
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(280,33-281,93); use=FStar.FiniteSet.Base.fsti(280,33-281,93)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_6e21d3d883ff5cb65a4413ea26374f45 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_6e21d3d883ff5cb65a4413ea26374f45 @x0))
    :qid typing_Tm_abs_6e21d3d883ff5cb65a4413ea26374f45))
  :named typing_Tm_abs_6e21d3d883ff5cb65a4413ea26374f45))
; typing_Tm_abs_98e2961b35625abb3a0e9132b1ce5db1
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_98e2961b35625abb3a0e9132b1ce5db1 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_98e2961b35625abb3a0e9132b1ce5db1))
; typing_Tm_abs_cba5802f7f515da5b03a10290687995d
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(152,2-152,30); use=FStar.FiniteSet.Base.fst(152,2-152,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_cba5802f7f515da5b03a10290687995d @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_cba5802f7f515da5b03a10290687995d @x0 @x1 @x2))
    :qid typing_Tm_abs_cba5802f7f515da5b03a10290687995d))
  :named typing_Tm_abs_cba5802f7f515da5b03a10290687995d))
; typing_Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd
;;; Fact-ids: Name FStar.FiniteSet.Base.difference; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(131,32-131,50); use=FStar.FiniteSet.Base.fst(131,32-131,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd @x0 @x1 @x2)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd @x0 @x1 @x2))
    :qid typing_Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd))
  :named typing_Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)








(declare-fun Tm_refine_92f4606fffb87477fa2cb0393ec71444 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(268,2-274,5); use=FStar.FiniteSet.Base.fst(268,2-274,5)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_92f4606fffb87477fa2cb0393ec71444 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_92f4606fffb87477fa2cb0393ec71444 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_92f4606fffb87477fa2cb0393ec71444))
  :named refinement_kinding_Tm_refine_92f4606fffb87477fa2cb0393ec71444))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(268,2-274,5); use=FStar.FiniteSet.Base.fst(268,2-274,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_92f4606fffb87477fa2cb0393ec71444 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(268,2-274,5); use=FStar.FiniteSet.Base.fst(268,2-274,5)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.FiniteSet.Base.set @x2))
          (HasType @x4 (FStar.FiniteSet.Base.set @x2))
          ;; def=FStar.FiniteSet.Base.fst(268,56-268,70); use=FStar.FiniteSet.Base.fst(268,2-274,5)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(268,56-268,70); use=FStar.FiniteSet.Base.fst(268,2-274,5)
           (FStar.FiniteSet.Base.disjoint @x2 @x3 @x4)))
         ;; def=FStar.FiniteSet.Base.fst(268,75-268,145); use=FStar.FiniteSet.Base.fst(268,2-274,5)
         (and
          ;; def=FStar.FiniteSet.Base.fst(268,75-268,108); use=FStar.FiniteSet.Base.fst(268,2-274,5)
          (= (FStar.FiniteSet.Base.difference @x2 (FStar.FiniteSet.Base.union @x2 @x3 @x4) @x3) @x4)
          ;; def=FStar.FiniteSet.Base.fst(268,112-268,145); use=FStar.FiniteSet.Base.fst(268,2-274,5)
          (= (FStar.FiniteSet.Base.difference @x2 (FStar.FiniteSet.Base.union @x2 @x3 @x4) @x4) @x3)))
        :qid refinement_interpretation_Tm_refine_92f4606fffb87477fa2cb0393ec71444.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_92f4606fffb87477fa2cb0393ec71444 @x2)))
    :qid refinement_interpretation_Tm_refine_92f4606fffb87477fa2cb0393ec71444))
  :named refinement_interpretation_Tm_refine_92f4606fffb87477fa2cb0393ec71444))
; haseq for Tm_refine_92f4606fffb87477fa2cb0393ec71444
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(268,2-274,5); use=FStar.FiniteSet.Base.fst(268,2-274,5)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_92f4606fffb87477fa2cb0393ec71444 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_92f4606fffb87477fa2cb0393ec71444 @x0))))
    :qid haseqTm_refine_92f4606fffb87477fa2cb0393ec71444))
  :named haseqTm_refine_92f4606fffb87477fa2cb0393ec71444))
; x: eqtype   -> squash (forall (s1: set x) (s2: set x).           disjoint s1 s2 ==> difference (union s1 s2) s1 == s2 /\ difference (union s1 s2) s2 == s1)
(declare-fun Tm_arrow_6e41780ee6d11ef9f100a65efa77befc () Term)
; kinding_Tm_arrow_6e41780ee6d11ef9f100a65efa77befc
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_6e41780ee6d11ef9f100a65efa77befc (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_6e41780ee6d11ef9f100a65efa77befc))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(268,23-268,29); use=FStar.FiniteSet.Base.fst(268,2-274,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_6e41780ee6d11ef9f100a65efa77befc)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_6e41780ee6d11ef9f100a65efa77befc))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_6e41780ee6d11ef9f100a65efa77befc))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_6e41780ee6d11ef9f100a65efa77befc))
; interpretation_Tm_arrow_6e41780ee6d11ef9f100a65efa77befc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(268,23-268,29); use=FStar.FiniteSet.Base.fst(268,2-274,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_6e41780ee6d11ef9f100a65efa77befc)
     (and
      ;; def=FStar.FiniteSet.Base.fst(268,23-268,29); use=FStar.FiniteSet.Base.fst(268,2-274,5)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_92f4606fffb87477fa2cb0393ec71444 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_6e41780ee6d11ef9f100a65efa77befc.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_6e41780ee6d11ef9f100a65efa77befc))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_6e41780ee6d11ef9f100a65efa77befc))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_6e41780ee6d11ef9f100a65efa77befc))
(declare-fun Tm_refine_0aa3217c92bd3f197c12febacc7a3d26 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_0aa3217c92bd3f197c12febacc7a3d26 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0aa3217c92bd3f197c12febacc7a3d26))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(268,2-274,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0aa3217c92bd3f197c12febacc7a3d26)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(268,2-274,5)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.eqtype)
         ;; def=FStar.FiniteSet.Base.fst(268,2-274,5); use=FStar.FiniteSet.Base.fst(268,2-274,5)
         (forall ((@x3 Term) (@x4 Term))
          (! (implies
            (and
             (HasType @x3 (FStar.FiniteSet.Base.set @x2))
             (HasType @x4 (FStar.FiniteSet.Base.set @x2))
             ;; def=FStar.FiniteSet.Base.fst(268,56-268,70); use=FStar.FiniteSet.Base.fst(268,2-274,5)
             (Valid
              ;; def=FStar.FiniteSet.Base.fst(268,56-268,70); use=FStar.FiniteSet.Base.fst(268,2-274,5)
              (FStar.FiniteSet.Base.disjoint @x2 @x3 @x4)))
            ;; def=FStar.FiniteSet.Base.fst(268,75-268,145); use=FStar.FiniteSet.Base.fst(268,2-274,5)
            (and
             ;; def=FStar.FiniteSet.Base.fst(268,75-268,108); use=FStar.FiniteSet.Base.fst(268,2-274,5)
             (=
              (FStar.FiniteSet.Base.difference @x2 (FStar.FiniteSet.Base.union @x2 @x3 @x4) @x3)
              @x4)
             ;; def=FStar.FiniteSet.Base.fst(268,112-268,145); use=FStar.FiniteSet.Base.fst(268,2-274,5)
             (=
              (FStar.FiniteSet.Base.difference @x2 (FStar.FiniteSet.Base.union @x2 @x3 @x4) @x4)
              @x3)))
           :qid refinement_interpretation_Tm_refine_0aa3217c92bd3f197c12febacc7a3d26.2)))
        :qid refinement_interpretation_Tm_refine_0aa3217c92bd3f197c12febacc7a3d26.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0aa3217c92bd3f197c12febacc7a3d26))
    :qid refinement_interpretation_Tm_refine_0aa3217c92bd3f197c12febacc7a3d26))
  :named refinement_interpretation_Tm_refine_0aa3217c92bd3f197c12febacc7a3d26))
; haseq for Tm_refine_0aa3217c92bd3f197c12febacc7a3d26
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0aa3217c92bd3f197c12febacc7a3d26))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_0aa3217c92bd3f197c12febacc7a3d26))

; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.FiniteSet.Base.union_of_disjoint_fact ==> p pure_result
;     ) ==>
;     (forall (a: Prims.eqtype).
;         (* - Could not prove post-condition *)
;         forall (s1: FStar.FiniteSet.Base.set a).
;           (* - Could not prove post-condition *)
;           forall (s2: FStar.FiniteSet.Base.set a).
;             (* - Could not prove post-condition *)
;             forall (_: Prims.squash (FStar.FiniteSet.Base.disjoint s1 s2)).
;               (* - Could not prove post-condition *)
;               FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.difference (FStar.FiniteSet.Base.union
;                         s1
;                         s2)
;                     s1)
;                 s2 /\
;               (forall (pure_result: Prims.unit).
;                   FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.difference (FStar.FiniteSet.Base.union
;                             s1
;                             s2)
;                         s1)
;                     s2 ==>
;                   FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.difference (FStar.FiniteSet.Base.union
;                             s1
;                             s2)
;                         s2)
;                     s1 /\
;                   (forall (pure_result: Prims.unit).
;                       FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.difference (FStar.FiniteSet.Base.union
;                                 s1
;                                 s2)
;                             s2)
;                         s1 ==>
;                       FStar.FiniteSet.Base.difference (FStar.FiniteSet.Base.union s1 s2) s1 == s2 /\
;                       FStar.FiniteSet.Base.difference (FStar.FiniteSet.Base.union s1 s2) s2 == s1))) /\
;     (forall (any_result:
;         (x: Prims.eqtype
;             -> Prims.squash (forall (s1: FStar.FiniteSet.Base.set x)
;                     (s2: FStar.FiniteSet.Base.set x).
;                     FStar.FiniteSet.Base.disjoint s1 s2 ==>
;                     FStar.FiniteSet.Base.difference (FStar.FiniteSet.Base.union s1 s2) s1 == s2 /\
;                     FStar.FiniteSet.Base.difference (FStar.FiniteSet.Base.union s1 s2) s2 == s1)))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype)
;               (s1: FStar.FiniteSet.Base.set x)
;               (s2: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.disjoint s1 s2 ==>
;               FStar.FiniteSet.Base.difference (FStar.FiniteSet.Base.union s1 s2) s1 == s2 /\
;               FStar.FiniteSet.Base.difference (FStar.FiniteSet.Base.union s1 s2) s2 == s1))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype)
;               (s1: FStar.FiniteSet.Base.set x)
;               (s2: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.disjoint s1 s2 ==>
;               FStar.FiniteSet.Base.difference (FStar.FiniteSet.Base.union s1 s2) s1 == s2 /\
;               FStar.FiniteSet.Base.difference (FStar.FiniteSet.Base.union s1 s2) s2 == s1)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union_of_disjoint_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(268,2-274,5)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(267,8-267,32); use=FStar.FiniteSet.Base.fst(268,2-274,5)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(267,8-267,32); use=FStar.FiniteSet.Base.fst(268,2-274,5)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(267,8-267,32); use=FStar.FiniteSet.Base.fst(268,2-274,5)
                (FStar.FiniteSet.Base.union_of_disjoint_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(268,2-274,5)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(268,2-274,5)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(268,2-274,5)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(268,2-274,5)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(268,2-274,5)
         (and
          ;; def=FStar.FiniteSet.Base.fst(268,2-274,5); use=FStar.FiniteSet.Base.fst(268,2-274,5)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.eqtype)
             ;; def=FStar.FiniteSet.Base.fst(268,2-274,5); use=FStar.FiniteSet.Base.fst(268,2-274,5)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (FStar.FiniteSet.Base.set @x2))
                ;; def=FStar.FiniteSet.Base.fst(268,2-274,5); use=FStar.FiniteSet.Base.fst(268,2-274,5)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 (FStar.FiniteSet.Base.set @x2))
                   ;; def=FStar.FiniteSet.Base.fst(270,4-274,5); use=FStar.FiniteSet.Base.fst(270,4-274,5)
                   (forall ((@x5 Term))
                    (! (implies
                      (HasType @x5 (Prims.squash (FStar.FiniteSet.Base.disjoint @x2 @x3 @x4)))
                      ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(272,6-272,12)
                      (and
                       ;; def=FStar.FiniteSet.Base.fst(272,13-272,51); use=FStar.FiniteSet.Base.fst(272,6-272,12)
                       (or
                        label_3
                        ;; def=FStar.FiniteSet.Base.fst(272,13-272,51); use=FStar.FiniteSet.Base.fst(272,6-272,12)
                        (Valid
                         ;; def=FStar.FiniteSet.Base.fst(272,13-272,51); use=FStar.FiniteSet.Base.fst(272,6-272,12)
                         (FStar.FunctionalExtensionality.feq
                          U_zero
                          U_zero
                          @x2
                          (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                          (FStar.FiniteSet.Base.difference
                           @x2
                           (FStar.FiniteSet.Base.union @x2 @x3 @x4)
                           @x3)
                          @x4)))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(272,6-272,12)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 Prims.unit)
                           ;; def=FStar.FiniteSet.Base.fst(272,13-272,51); use=FStar.FiniteSet.Base.fst(272,6-272,12)
                           (Valid
                            ;; def=FStar.FiniteSet.Base.fst(272,13-272,51); use=FStar.FiniteSet.Base.fst(272,6-272,12)
                            (FStar.FunctionalExtensionality.feq
                             U_zero
                             U_zero
                             @x2
                             (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                             (FStar.FiniteSet.Base.difference
                              @x2
                              (FStar.FiniteSet.Base.union @x2 @x3 @x4)
                              @x3)
                             @x4)))
                          ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(273,6-273,12)
                          (and
                           ;; def=FStar.FiniteSet.Base.fst(273,13-273,51); use=FStar.FiniteSet.Base.fst(273,6-273,12)
                           (or
                            label_4
                            ;; def=FStar.FiniteSet.Base.fst(273,13-273,51); use=FStar.FiniteSet.Base.fst(273,6-273,12)
                            (Valid
                             ;; def=FStar.FiniteSet.Base.fst(273,13-273,51); use=FStar.FiniteSet.Base.fst(273,6-273,12)
                             (FStar.FunctionalExtensionality.feq
                              U_zero
                              U_zero
                              @x2
                              (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                              (FStar.FiniteSet.Base.difference
                               @x2
                               (FStar.FiniteSet.Base.union @x2 @x3 @x4)
                               @x4)
                              @x3)))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(273,6-273,12)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 Prims.unit)
                               ;; def=FStar.FiniteSet.Base.fst(273,13-273,51); use=FStar.FiniteSet.Base.fst(273,6-273,12)
                               (Valid
                                ;; def=FStar.FiniteSet.Base.fst(273,13-273,51); use=FStar.FiniteSet.Base.fst(273,6-273,12)
                                (FStar.FunctionalExtensionality.feq
                                 U_zero
                                 U_zero
                                 @x2
                                 (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                                 (FStar.FiniteSet.Base.difference
                                  @x2
                                  (FStar.FiniteSet.Base.union @x2 @x3 @x4)
                                  @x4)
                                 @x3)))
                              ;; def=FStar.FiniteSet.Base.fst(270,33-270,103); use=FStar.FiniteSet.Base.fst(273,6-273,51)
                              (and
                               ;; def=FStar.FiniteSet.Base.fst(270,33-270,66); use=FStar.FiniteSet.Base.fst(273,6-273,51)
                               (or
                                label_5
                                ;; def=FStar.FiniteSet.Base.fst(270,33-270,66); use=FStar.FiniteSet.Base.fst(273,6-273,51)
                                (=
                                 (FStar.FiniteSet.Base.difference
                                  @x2
                                  (FStar.FiniteSet.Base.union @x2 @x3 @x4)
                                  @x3)
                                 @x4))
                               ;; def=FStar.FiniteSet.Base.fst(270,70-270,103); use=FStar.FiniteSet.Base.fst(273,6-273,51)
                               (or
                                label_6
                                ;; def=FStar.FiniteSet.Base.fst(270,70-270,103); use=FStar.FiniteSet.Base.fst(273,6-273,51)
                                (=
                                 (FStar.FiniteSet.Base.difference
                                  @x2
                                  (FStar.FiniteSet.Base.union @x2 @x3 @x4)
                                  @x4)
                                 @x3))))
                             :qid @query.8))))
                         :qid @query.7))))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(268,2-274,5)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Tm_arrow_6e41780ee6d11ef9f100a65efa77befc)
             ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(268,2-274,5)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Tm_refine_0aa3217c92bd3f197c12febacc7a3d26)
                ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(268,2-274,5)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 Tm_refine_0aa3217c92bd3f197c12febacc7a3d26)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(268,2-274,5)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(268,2-274,5)
                    (ApplyTT @x1 @x4)))
                  :qid @query.11)))
               :qid @query.10)))
            :qid @query.9))))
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

; QUERY ID: (FStar.FiniteSet.Base.union_of_disjoint_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.intersection (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.intersection_contains_fact (Dummy_sort) Term)
(declare-fun Tm_abs_981f9144dcd6c008c34607b9bc2180f1 (Term Term Term) Term)
(declare-fun Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe (Term Term Term) Term)
(declare-fun Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d (Term) Term)
(declare-fun Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa (Term Term) Term)
(declare-fun Tm_abs_c73611edb3be9bd898a0acfddae4ef35 () Term)
; Equation for FStar.FiniteSet.Base.intersection_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
     (FStar.FiniteSet.Base.intersection_contains_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_c73611edb3be9bd898a0acfddae4ef35))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
      (FStar.FiniteSet.Base.intersection_contains_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.intersection_contains_fact))
  :named defn_equation_FStar.FiniteSet.Base.intersection_contains_fact))
; Equation for FStar.FiniteSet.Base.intersection
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(117,4-117,16); use=FStar.FiniteSet.Base.fst(117,4-117,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)
     (FStar.FiniteSet.Base.intro_set
      @x0
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       U_zero
       @x0
       (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
       (Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x0 @x1 @x2))
      (FStar.Ghost.hide
       U_zero
       (Prims.list U_zero @x0)
       (FStar.FiniteSet.Base.intersect_lists
        @x0
        (FStar.FiniteSet.Base.set_as_list @x0 @x1)
        (FStar.FiniteSet.Base.set_as_list @x0 @x2)))))
    :pattern ((FStar.FiniteSet.Base.intersection @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.intersection))
  :named equation_FStar.FiniteSet.Base.intersection))
; Equation for FStar.FiniteSet.Base.intersection_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
      (FStar.FiniteSet.Base.intersection_contains_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(289,2-290,56); use=FStar.FiniteSet.Base.fsti(289,2-290,56)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         (HasType @x4 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(290,4-290,56); use=FStar.FiniteSet.Base.fsti(290,4-290,56)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(290,4-290,30); use=FStar.FiniteSet.Base.fsti(290,4-290,30)
         (BoxBool_proj_0
          (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
         ;; def=FStar.FiniteSet.Base.fsti(290,36-290,56); use=FStar.FiniteSet.Base.fsti(290,36-290,56)
         (and
          ;; def=FStar.FiniteSet.Base.fsti(290,36-290,44); use=FStar.FiniteSet.Base.fsti(290,36-290,44)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2))
          ;; def=FStar.FiniteSet.Base.fsti(290,48-290,56); use=FStar.FiniteSet.Base.fsti(290,48-290,56)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3)))))
       :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.intersection_contains_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
      (FStar.FiniteSet.Base.intersection_contains_fact @u0))
    :qid equation_FStar.FiniteSet.Base.intersection_contains_fact))
  :named equation_FStar.FiniteSet.Base.intersection_contains_fact))
; interpretation_Tm_abs_981f9144dcd6c008c34607b9bc2180f1
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,45-290,56); use=FStar.FiniteSet.Base.fsti(289,45-290,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_981f9144dcd6c008c34607b9bc2180f1 @x1 @x2 @x3) @x0)
     (Prims.l_iff
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
      (Prims.l_and
       (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
       (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x3)))))
    :pattern ((ApplyTT (Tm_abs_981f9144dcd6c008c34607b9bc2180f1 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_981f9144dcd6c008c34607b9bc2180f1))
  :named interpretation_Tm_abs_981f9144dcd6c008c34607b9bc2180f1))
; interpretation_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(118,32-118,44); use=FStar.FiniteSet.Base.fst(118,32-118,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x1 @x2 @x3) @x0)
     (Prims.op_AmpAmp (ApplyTT @x2 @x0) (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe))
  :named interpretation_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe))
; interpretation_Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,33-290,56); use=FStar.FiniteSet.Base.fsti(289,33-290,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d @x1) @x0))
    :qid interpretation_Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d))
  :named interpretation_Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d))
; interpretation_Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,45-290,56); use=FStar.FiniteSet.Base.fsti(289,45-290,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_981f9144dcd6c008c34607b9bc2180f1 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa @x1 @x2) @x0))
    :qid interpretation_Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa))
  :named interpretation_Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa))
; interpretation_Tm_abs_c73611edb3be9bd898a0acfddae4ef35
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,21-290,56); use=FStar.FiniteSet.Base.fsti(289,21-290,56)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_c73611edb3be9bd898a0acfddae4ef35 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d @x0)))
    :pattern ((ApplyTT Tm_abs_c73611edb3be9bd898a0acfddae4ef35 @x0))
    :qid interpretation_Tm_abs_c73611edb3be9bd898a0acfddae4ef35))
  :named interpretation_Tm_abs_c73611edb3be9bd898a0acfddae4ef35))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_c73611edb3be9bd898a0acfddae4ef35))
   ;; def=FStar.FiniteSet.Base.fsti(289,2-290,56); use=FStar.FiniteSet.Base.fsti(289,2-290,56)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       (HasType @x3 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(290,4-290,56); use=FStar.FiniteSet.Base.fsti(290,4-290,56)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(290,4-290,30); use=FStar.FiniteSet.Base.fsti(290,4-290,30)
       (BoxBool_proj_0
        (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
       ;; def=FStar.FiniteSet.Base.fsti(290,36-290,56); use=FStar.FiniteSet.Base.fsti(290,36-290,56)
       (and
        ;; def=FStar.FiniteSet.Base.fsti(290,36-290,44); use=FStar.FiniteSet.Base.fsti(290,36-290,44)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(290,48-290,56); use=FStar.FiniteSet.Base.fsti(290,48-290,56)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))))
     :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
     :qid l_quant_interp_53bf9f88a1efadba6691da4e2aeda105)))
  :named l_quant_interp_53bf9f88a1efadba6691da4e2aeda105))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(117,4-117,16); use=FStar.FiniteSet.Base.fst(117,4-117,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.FiniteSet.Base.set @x0))
      (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.intersection @x0 @x1 @x2) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.intersection @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.intersection))
  :named typing_FStar.FiniteSet.Base.intersection))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.intersection_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.intersection_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.intersection_contains_fact))
  :named typing_FStar.FiniteSet.Base.intersection_contains_fact))
; typing_Tm_abs_981f9144dcd6c008c34607b9bc2180f1
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,45-290,56); use=FStar.FiniteSet.Base.fsti(289,45-290,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_981f9144dcd6c008c34607b9bc2180f1 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_981f9144dcd6c008c34607b9bc2180f1 @x0 @x1 @x2))
    :qid typing_Tm_abs_981f9144dcd6c008c34607b9bc2180f1))
  :named typing_Tm_abs_981f9144dcd6c008c34607b9bc2180f1))
; typing_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(118,32-118,44); use=FStar.FiniteSet.Base.fst(118,32-118,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x0 @x1 @x2)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x0 @x1 @x2))
    :qid typing_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe))
  :named typing_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe))
; typing_Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,33-290,56); use=FStar.FiniteSet.Base.fsti(289,33-290,56)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d @x0))
    :qid typing_Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d))
  :named typing_Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d))
; typing_Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,45-290,56); use=FStar.FiniteSet.Base.fsti(289,45-290,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa @x0 @x1))
    :qid typing_Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa))
  :named typing_Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa))
; typing_Tm_abs_c73611edb3be9bd898a0acfddae4ef35
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_c73611edb3be9bd898a0acfddae4ef35 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_c73611edb3be9bd898a0acfddae4ef35))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.intersection_contains_fact ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intersection_contains_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(278,2-278,4)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(277,8-277,36); use=FStar.FiniteSet.Base.fst(278,2-278,4)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(277,8-277,36); use=FStar.FiniteSet.Base.fst(278,2-278,4)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(277,8-277,36); use=FStar.FiniteSet.Base.fst(278,2-278,4)
                (FStar.FiniteSet.Base.intersection_contains_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(278,2-278,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(278,2-278,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(278,2-278,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(278,2-278,4)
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

; QUERY ID: (FStar.FiniteSet.Base.intersection_contains_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.union_idempotent_right_fact (Dummy_sort) Term)
(declare-fun Tm_abs_25c979e081dfd298722e301dba16738d (Term Term) Term)
(declare-fun Tm_abs_28d632ee464d092f39c2ba3b603a633d (Term) Term)
(declare-fun Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9 () Term)
; Equation for FStar.FiniteSet.Base.union_idempotent_right_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
     (FStar.FiniteSet.Base.union_idempotent_right_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
      (FStar.FiniteSet.Base.union_idempotent_right_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.union_idempotent_right_fact))
  :named defn_equation_FStar.FiniteSet.Base.union_idempotent_right_fact))
; Equation for FStar.FiniteSet.Base.union_idempotent_right_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
      (FStar.FiniteSet.Base.union_idempotent_right_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(298,2-299,41); use=FStar.FiniteSet.Base.fsti(298,2-299,41)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(299,4-299,41); use=FStar.FiniteSet.Base.fsti(299,4-299,41)
        (=
         (FStar.FiniteSet.Base.union @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x3) @x3)
         (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
       :pattern ((FStar.FiniteSet.Base.union @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x3) @x3))
       :qid equation_FStar.FiniteSet.Base.union_idempotent_right_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
      (FStar.FiniteSet.Base.union_idempotent_right_fact @u0))
    :qid equation_FStar.FiniteSet.Base.union_idempotent_right_fact))
  :named equation_FStar.FiniteSet.Base.union_idempotent_right_fact))
; interpretation_Tm_abs_25c979e081dfd298722e301dba16738d
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(298,33-299,41); use=FStar.FiniteSet.Base.fsti(298,33-299,41)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_25c979e081dfd298722e301dba16738d @x1 @x2) @x0)
     (Prims.eq2
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (FStar.FiniteSet.Base.union @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x0) @x0)
      (FStar.FiniteSet.Base.union @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_25c979e081dfd298722e301dba16738d @x1 @x2) @x0))
    :qid interpretation_Tm_abs_25c979e081dfd298722e301dba16738d))
  :named interpretation_Tm_abs_25c979e081dfd298722e301dba16738d))
; interpretation_Tm_abs_28d632ee464d092f39c2ba3b603a633d
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(298,33-299,41); use=FStar.FiniteSet.Base.fsti(298,33-299,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_28d632ee464d092f39c2ba3b603a633d @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_25c979e081dfd298722e301dba16738d @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_28d632ee464d092f39c2ba3b603a633d @x1) @x0))
    :qid interpretation_Tm_abs_28d632ee464d092f39c2ba3b603a633d))
  :named interpretation_Tm_abs_28d632ee464d092f39c2ba3b603a633d))
; interpretation_Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(298,21-299,41); use=FStar.FiniteSet.Base.fsti(298,21-299,41)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_28d632ee464d092f39c2ba3b603a633d @x0)))
    :pattern ((ApplyTT Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9 @x0))
    :qid interpretation_Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9))
  :named interpretation_Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9))
   ;; def=FStar.FiniteSet.Base.fsti(298,2-299,41); use=FStar.FiniteSet.Base.fsti(298,2-299,41)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(299,4-299,41); use=FStar.FiniteSet.Base.fsti(299,4-299,41)
      (=
       (FStar.FiniteSet.Base.union @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2) @x2)
       (FStar.FiniteSet.Base.union @x0 @x1 @x2)))
     :pattern ((FStar.FiniteSet.Base.union @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2) @x2))
     :qid l_quant_interp_84989b78090afee84fe78ef0d456aeb3)))
  :named l_quant_interp_84989b78090afee84fe78ef0d456aeb3))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_idempotent_right_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_idempotent_right_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_idempotent_right_fact))
  :named typing_FStar.FiniteSet.Base.union_idempotent_right_fact))
; typing_Tm_abs_25c979e081dfd298722e301dba16738d
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(298,33-299,41); use=FStar.FiniteSet.Base.fsti(298,33-299,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_25c979e081dfd298722e301dba16738d @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_25c979e081dfd298722e301dba16738d @x0 @x1))
    :qid typing_Tm_abs_25c979e081dfd298722e301dba16738d))
  :named typing_Tm_abs_25c979e081dfd298722e301dba16738d))
; typing_Tm_abs_28d632ee464d092f39c2ba3b603a633d
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(298,33-299,41); use=FStar.FiniteSet.Base.fsti(298,33-299,41)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_28d632ee464d092f39c2ba3b603a633d @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_28d632ee464d092f39c2ba3b603a633d @x0))
    :qid typing_Tm_abs_28d632ee464d092f39c2ba3b603a633d))
  :named typing_Tm_abs_28d632ee464d092f39c2ba3b603a633d))
; typing_Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_abfe509df7dff4d3784bed523ad265fe (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(282,2-283,58); use=FStar.FiniteSet.Base.fst(282,2-283,58)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_abfe509df7dff4d3784bed523ad265fe @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_abfe509df7dff4d3784bed523ad265fe @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_abfe509df7dff4d3784bed523ad265fe))
  :named refinement_kinding_Tm_refine_abfe509df7dff4d3784bed523ad265fe))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(282,2-283,58); use=FStar.FiniteSet.Base.fst(282,2-283,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_abfe509df7dff4d3784bed523ad265fe @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(282,2-283,58); use=FStar.FiniteSet.Base.fst(282,2-283,58)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.FiniteSet.Base.set @x2))
          (HasType @x4 (FStar.FiniteSet.Base.set @x2)))
         ;; def=FStar.FiniteSet.Base.fst(282,56-282,93); use=FStar.FiniteSet.Base.fst(282,2-283,58)
         (=
          (FStar.FiniteSet.Base.union @x2 (FStar.FiniteSet.Base.union @x2 @x3 @x4) @x4)
          (FStar.FiniteSet.Base.union @x2 @x3 @x4)))
        :qid refinement_interpretation_Tm_refine_abfe509df7dff4d3784bed523ad265fe.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_abfe509df7dff4d3784bed523ad265fe @x2)))
    :qid refinement_interpretation_Tm_refine_abfe509df7dff4d3784bed523ad265fe))
  :named refinement_interpretation_Tm_refine_abfe509df7dff4d3784bed523ad265fe))
; haseq for Tm_refine_abfe509df7dff4d3784bed523ad265fe
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(282,2-283,58); use=FStar.FiniteSet.Base.fst(282,2-283,58)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_abfe509df7dff4d3784bed523ad265fe @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_abfe509df7dff4d3784bed523ad265fe @x0))))
    :qid haseqTm_refine_abfe509df7dff4d3784bed523ad265fe))
  :named haseqTm_refine_abfe509df7dff4d3784bed523ad265fe))
; x: eqtype -> squash (forall (s1: set x) (s2: set x). union (union s1 s2) s2 == union s1 s2)
(declare-fun Tm_arrow_8f29f738ada9434c962502b9faca2772 () Term)
; kinding_Tm_arrow_8f29f738ada9434c962502b9faca2772
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_8f29f738ada9434c962502b9faca2772 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_8f29f738ada9434c962502b9faca2772))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(282,23-282,29); use=FStar.FiniteSet.Base.fst(282,2-283,58)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_8f29f738ada9434c962502b9faca2772)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_8f29f738ada9434c962502b9faca2772))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_8f29f738ada9434c962502b9faca2772))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_8f29f738ada9434c962502b9faca2772))
; interpretation_Tm_arrow_8f29f738ada9434c962502b9faca2772
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(282,23-282,29); use=FStar.FiniteSet.Base.fst(282,2-283,58)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_8f29f738ada9434c962502b9faca2772)
     (and
      ;; def=FStar.FiniteSet.Base.fst(282,23-282,29); use=FStar.FiniteSet.Base.fst(282,2-283,58)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_abfe509df7dff4d3784bed523ad265fe @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_8f29f738ada9434c962502b9faca2772.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_8f29f738ada9434c962502b9faca2772))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_8f29f738ada9434c962502b9faca2772))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_8f29f738ada9434c962502b9faca2772))
(declare-fun Tm_refine_b518570bebb42c2f0b86186930ca89e8 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b518570bebb42c2f0b86186930ca89e8 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b518570bebb42c2f0b86186930ca89e8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(282,2-283,58)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b518570bebb42c2f0b86186930ca89e8)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(282,2-283,58)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.eqtype)
         ;; def=FStar.FiniteSet.Base.fst(282,2-283,58); use=FStar.FiniteSet.Base.fst(282,2-283,58)
         (forall ((@x3 Term) (@x4 Term))
          (! (implies
            (and
             (HasType @x3 (FStar.FiniteSet.Base.set @x2))
             (HasType @x4 (FStar.FiniteSet.Base.set @x2)))
            ;; def=FStar.FiniteSet.Base.fst(282,56-282,93); use=FStar.FiniteSet.Base.fst(282,2-283,58)
            (=
             (FStar.FiniteSet.Base.union @x2 (FStar.FiniteSet.Base.union @x2 @x3 @x4) @x4)
             (FStar.FiniteSet.Base.union @x2 @x3 @x4)))
           :qid refinement_interpretation_Tm_refine_b518570bebb42c2f0b86186930ca89e8.2)))
        :qid refinement_interpretation_Tm_refine_b518570bebb42c2f0b86186930ca89e8.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b518570bebb42c2f0b86186930ca89e8))
    :qid refinement_interpretation_Tm_refine_b518570bebb42c2f0b86186930ca89e8))
  :named refinement_interpretation_Tm_refine_b518570bebb42c2f0b86186930ca89e8))
; haseq for Tm_refine_b518570bebb42c2f0b86186930ca89e8
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b518570bebb42c2f0b86186930ca89e8))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_b518570bebb42c2f0b86186930ca89e8))

; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.union_idempotent_right_fact ==> p pure_result) ==>
;     (forall (a: Prims.eqtype).
;         (* - Could not prove post-condition *)
;         forall (s1: FStar.FiniteSet.Base.set a).
;           (* - Could not prove post-condition *)
;           forall (s2: FStar.FiniteSet.Base.set a).
;             (* - Could not prove post-condition *)
;             FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.union (FStar.FiniteSet.Base.union
;                       s1
;                       s2)
;                   s2)
;               (FStar.FiniteSet.Base.union s1 s2) /\
;             (forall (pure_result: Prims.unit).
;                 FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.union (FStar.FiniteSet.Base.union
;                           s1
;                           s2)
;                       s2)
;                   (FStar.FiniteSet.Base.union s1 s2) ==>
;                 FStar.FiniteSet.Base.union (FStar.FiniteSet.Base.union s1 s2) s2 ==
;                 FStar.FiniteSet.Base.union s1 s2)) /\
;     (forall (any_result:
;         (x: Prims.eqtype
;             -> Prims.squash (forall (s1: FStar.FiniteSet.Base.set x)
;                     (s2: FStar.FiniteSet.Base.set x).
;                     FStar.FiniteSet.Base.union (FStar.FiniteSet.Base.union s1 s2) s2 ==
;                     FStar.FiniteSet.Base.union s1 s2)))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype)
;               (s1: FStar.FiniteSet.Base.set x)
;               (s2: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.union (FStar.FiniteSet.Base.union s1 s2) s2 ==
;               FStar.FiniteSet.Base.union s1 s2))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype)
;               (s1: FStar.FiniteSet.Base.set x)
;               (s2: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.union (FStar.FiniteSet.Base.union s1 s2) s2 ==
;               FStar.FiniteSet.Base.union s1 s2)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union_idempotent_right_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(282,2-283,58)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(281,8-281,37); use=FStar.FiniteSet.Base.fst(282,2-283,58)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(281,8-281,37); use=FStar.FiniteSet.Base.fst(282,2-283,58)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(281,8-281,37); use=FStar.FiniteSet.Base.fst(282,2-283,58)
                (FStar.FiniteSet.Base.union_idempotent_right_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(282,2-283,58)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(282,2-283,58)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(282,2-283,58)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(282,2-283,58)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(282,2-283,58)
         (and
          ;; def=FStar.FiniteSet.Base.fst(282,2-283,58); use=FStar.FiniteSet.Base.fst(282,2-283,58)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.eqtype)
             ;; def=FStar.FiniteSet.Base.fst(282,2-283,58); use=FStar.FiniteSet.Base.fst(282,2-283,58)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (FStar.FiniteSet.Base.set @x2))
                ;; def=FStar.FiniteSet.Base.fst(282,2-283,58); use=FStar.FiniteSet.Base.fst(282,2-283,58)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 (FStar.FiniteSet.Base.set @x2))
                   ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(283,7-283,13)
                   (and
                    ;; def=FStar.FiniteSet.Base.fst(283,14-283,58); use=FStar.FiniteSet.Base.fst(283,7-283,13)
                    (or
                     label_3
                     ;; def=FStar.FiniteSet.Base.fst(283,14-283,58); use=FStar.FiniteSet.Base.fst(283,7-283,13)
                     (Valid
                      ;; def=FStar.FiniteSet.Base.fst(283,14-283,58); use=FStar.FiniteSet.Base.fst(283,7-283,13)
                      (FStar.FunctionalExtensionality.feq
                       U_zero
                       U_zero
                       @x2
                       (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                       (FStar.FiniteSet.Base.union @x2 (FStar.FiniteSet.Base.union @x2 @x3 @x4) @x4)
                       (FStar.FiniteSet.Base.union @x2 @x3 @x4))))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(283,7-283,13)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 Prims.unit)
                        ;; def=FStar.FiniteSet.Base.fst(283,14-283,58); use=FStar.FiniteSet.Base.fst(283,7-283,13)
                        (Valid
                         ;; def=FStar.FiniteSet.Base.fst(283,14-283,58); use=FStar.FiniteSet.Base.fst(283,7-283,13)
                         (FStar.FunctionalExtensionality.feq
                          U_zero
                          U_zero
                          @x2
                          (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                          (FStar.FiniteSet.Base.union
                           @x2
                           (FStar.FiniteSet.Base.union @x2 @x3 @x4)
                           @x4)
                          (FStar.FiniteSet.Base.union @x2 @x3 @x4))))
                       ;; def=FStar.FiniteSet.Base.fst(282,56-282,93); use=FStar.FiniteSet.Base.fst(283,7-283,58)
                       (or
                        label_4
                        ;; def=FStar.FiniteSet.Base.fst(282,56-282,93); use=FStar.FiniteSet.Base.fst(283,7-283,58)
                        (=
                         (FStar.FiniteSet.Base.union
                          @x2
                          (FStar.FiniteSet.Base.union @x2 @x3 @x4)
                          @x4)
                         (FStar.FiniteSet.Base.union @x2 @x3 @x4))))
                      :qid @query.6))))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(282,2-283,58)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Tm_arrow_8f29f738ada9434c962502b9faca2772)
             ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(282,2-283,58)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Tm_refine_b518570bebb42c2f0b86186930ca89e8)
                ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(282,2-283,58)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 Tm_refine_b518570bebb42c2f0b86186930ca89e8)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(282,2-283,58)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(282,2-283,58)
                    (ApplyTT @x1 @x4)))
                  :qid @query.9)))
               :qid @query.8)))
            :qid @query.7))))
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

; QUERY ID: (FStar.FiniteSet.Base.union_idempotent_right_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.union_idempotent_left_fact (Dummy_sort) Term)
(declare-fun Tm_abs_b45ffaf1b801778ac8f53ce7949034e8 (Term) Term)
(declare-fun Tm_abs_bc90518925c9dc636386b241e3b3ad55 (Term Term) Term)
(declare-fun Tm_abs_c1e49b27ff3fac15895ae558ebb724f6 () Term)
; Equation for FStar.FiniteSet.Base.union_idempotent_left_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
     (FStar.FiniteSet.Base.union_idempotent_left_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_c1e49b27ff3fac15895ae558ebb724f6))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
      (FStar.FiniteSet.Base.union_idempotent_left_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.union_idempotent_left_fact))
  :named defn_equation_FStar.FiniteSet.Base.union_idempotent_left_fact))
; Equation for FStar.FiniteSet.Base.union_idempotent_left_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
      (FStar.FiniteSet.Base.union_idempotent_left_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(307,2-308,41); use=FStar.FiniteSet.Base.fsti(307,2-308,41)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(308,4-308,41); use=FStar.FiniteSet.Base.fsti(308,4-308,41)
        (=
         (FStar.FiniteSet.Base.union @x1 @x2 (FStar.FiniteSet.Base.union @x1 @x2 @x3))
         (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
       :pattern ((FStar.FiniteSet.Base.union @x1 @x2 (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.union_idempotent_left_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
      (FStar.FiniteSet.Base.union_idempotent_left_fact @u0))
    :qid equation_FStar.FiniteSet.Base.union_idempotent_left_fact))
  :named equation_FStar.FiniteSet.Base.union_idempotent_left_fact))
; interpretation_Tm_abs_b45ffaf1b801778ac8f53ce7949034e8
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(307,33-308,41); use=FStar.FiniteSet.Base.fsti(307,33-308,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_b45ffaf1b801778ac8f53ce7949034e8 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_bc90518925c9dc636386b241e3b3ad55 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_b45ffaf1b801778ac8f53ce7949034e8 @x1) @x0))
    :qid interpretation_Tm_abs_b45ffaf1b801778ac8f53ce7949034e8))
  :named interpretation_Tm_abs_b45ffaf1b801778ac8f53ce7949034e8))
; interpretation_Tm_abs_bc90518925c9dc636386b241e3b3ad55
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(307,33-308,41); use=FStar.FiniteSet.Base.fsti(307,33-308,41)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_bc90518925c9dc636386b241e3b3ad55 @x1 @x2) @x0)
     (Prims.eq2
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (FStar.FiniteSet.Base.union @x1 @x2 (FStar.FiniteSet.Base.union @x1 @x2 @x0))
      (FStar.FiniteSet.Base.union @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_bc90518925c9dc636386b241e3b3ad55 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_bc90518925c9dc636386b241e3b3ad55))
  :named interpretation_Tm_abs_bc90518925c9dc636386b241e3b3ad55))
; interpretation_Tm_abs_c1e49b27ff3fac15895ae558ebb724f6
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(307,21-308,41); use=FStar.FiniteSet.Base.fsti(307,21-308,41)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_c1e49b27ff3fac15895ae558ebb724f6 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_b45ffaf1b801778ac8f53ce7949034e8 @x0)))
    :pattern ((ApplyTT Tm_abs_c1e49b27ff3fac15895ae558ebb724f6 @x0))
    :qid interpretation_Tm_abs_c1e49b27ff3fac15895ae558ebb724f6))
  :named interpretation_Tm_abs_c1e49b27ff3fac15895ae558ebb724f6))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_c1e49b27ff3fac15895ae558ebb724f6))
   ;; def=FStar.FiniteSet.Base.fsti(307,2-308,41); use=FStar.FiniteSet.Base.fsti(307,2-308,41)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(308,4-308,41); use=FStar.FiniteSet.Base.fsti(308,4-308,41)
      (=
       (FStar.FiniteSet.Base.union @x0 @x1 (FStar.FiniteSet.Base.union @x0 @x1 @x2))
       (FStar.FiniteSet.Base.union @x0 @x1 @x2)))
     :pattern ((FStar.FiniteSet.Base.union @x0 @x1 (FStar.FiniteSet.Base.union @x0 @x1 @x2)))
     :qid l_quant_interp_d724e9f732620a27d498959d578a7f08)))
  :named l_quant_interp_d724e9f732620a27d498959d578a7f08))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_idempotent_left_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_idempotent_left_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_idempotent_left_fact))
  :named typing_FStar.FiniteSet.Base.union_idempotent_left_fact))
; typing_Tm_abs_b45ffaf1b801778ac8f53ce7949034e8
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(307,33-308,41); use=FStar.FiniteSet.Base.fsti(307,33-308,41)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_b45ffaf1b801778ac8f53ce7949034e8 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_b45ffaf1b801778ac8f53ce7949034e8 @x0))
    :qid typing_Tm_abs_b45ffaf1b801778ac8f53ce7949034e8))
  :named typing_Tm_abs_b45ffaf1b801778ac8f53ce7949034e8))
; typing_Tm_abs_bc90518925c9dc636386b241e3b3ad55
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(307,33-308,41); use=FStar.FiniteSet.Base.fsti(307,33-308,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_bc90518925c9dc636386b241e3b3ad55 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_bc90518925c9dc636386b241e3b3ad55 @x0 @x1))
    :qid typing_Tm_abs_bc90518925c9dc636386b241e3b3ad55))
  :named typing_Tm_abs_bc90518925c9dc636386b241e3b3ad55))
; typing_Tm_abs_c1e49b27ff3fac15895ae558ebb724f6
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_c1e49b27ff3fac15895ae558ebb724f6 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_c1e49b27ff3fac15895ae558ebb724f6))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_20b2195c90c59e14fc540267b5a6ec72 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(287,2-288,58); use=FStar.FiniteSet.Base.fst(287,2-288,58)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_20b2195c90c59e14fc540267b5a6ec72 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_20b2195c90c59e14fc540267b5a6ec72 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_20b2195c90c59e14fc540267b5a6ec72))
  :named refinement_kinding_Tm_refine_20b2195c90c59e14fc540267b5a6ec72))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(287,2-288,58); use=FStar.FiniteSet.Base.fst(287,2-288,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_20b2195c90c59e14fc540267b5a6ec72 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(287,2-288,58); use=FStar.FiniteSet.Base.fst(287,2-288,58)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.FiniteSet.Base.set @x2))
          (HasType @x4 (FStar.FiniteSet.Base.set @x2)))
         ;; def=FStar.FiniteSet.Base.fst(287,56-287,93); use=FStar.FiniteSet.Base.fst(287,2-288,58)
         (=
          (FStar.FiniteSet.Base.union @x2 @x3 (FStar.FiniteSet.Base.union @x2 @x3 @x4))
          (FStar.FiniteSet.Base.union @x2 @x3 @x4)))
        :qid refinement_interpretation_Tm_refine_20b2195c90c59e14fc540267b5a6ec72.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_20b2195c90c59e14fc540267b5a6ec72 @x2)))
    :qid refinement_interpretation_Tm_refine_20b2195c90c59e14fc540267b5a6ec72))
  :named refinement_interpretation_Tm_refine_20b2195c90c59e14fc540267b5a6ec72))
; haseq for Tm_refine_20b2195c90c59e14fc540267b5a6ec72
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(287,2-288,58); use=FStar.FiniteSet.Base.fst(287,2-288,58)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_20b2195c90c59e14fc540267b5a6ec72 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_20b2195c90c59e14fc540267b5a6ec72 @x0))))
    :qid haseqTm_refine_20b2195c90c59e14fc540267b5a6ec72))
  :named haseqTm_refine_20b2195c90c59e14fc540267b5a6ec72))
; x: eqtype -> squash (forall (s1: set x) (s2: set x). union s1 (union s1 s2) == union s1 s2)
(declare-fun Tm_arrow_fbce961bcb12261df88cc0b4138d0828 () Term)
; kinding_Tm_arrow_fbce961bcb12261df88cc0b4138d0828
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_fbce961bcb12261df88cc0b4138d0828 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_fbce961bcb12261df88cc0b4138d0828))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(287,23-287,29); use=FStar.FiniteSet.Base.fst(287,2-288,58)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_fbce961bcb12261df88cc0b4138d0828)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_fbce961bcb12261df88cc0b4138d0828))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_fbce961bcb12261df88cc0b4138d0828))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_fbce961bcb12261df88cc0b4138d0828))
; interpretation_Tm_arrow_fbce961bcb12261df88cc0b4138d0828
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(287,23-287,29); use=FStar.FiniteSet.Base.fst(287,2-288,58)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fbce961bcb12261df88cc0b4138d0828)
     (and
      ;; def=FStar.FiniteSet.Base.fst(287,23-287,29); use=FStar.FiniteSet.Base.fst(287,2-288,58)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_20b2195c90c59e14fc540267b5a6ec72 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_fbce961bcb12261df88cc0b4138d0828.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_fbce961bcb12261df88cc0b4138d0828))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_fbce961bcb12261df88cc0b4138d0828))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_fbce961bcb12261df88cc0b4138d0828))
(declare-fun Tm_refine_35eacf0f6f10dd60655f66e2e052c8ca () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_35eacf0f6f10dd60655f66e2e052c8ca (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_35eacf0f6f10dd60655f66e2e052c8ca))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(287,2-288,58)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_35eacf0f6f10dd60655f66e2e052c8ca)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(287,2-288,58)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.eqtype)
         ;; def=FStar.FiniteSet.Base.fst(287,2-288,58); use=FStar.FiniteSet.Base.fst(287,2-288,58)
         (forall ((@x3 Term) (@x4 Term))
          (! (implies
            (and
             (HasType @x3 (FStar.FiniteSet.Base.set @x2))
             (HasType @x4 (FStar.FiniteSet.Base.set @x2)))
            ;; def=FStar.FiniteSet.Base.fst(287,56-287,93); use=FStar.FiniteSet.Base.fst(287,2-288,58)
            (=
             (FStar.FiniteSet.Base.union @x2 @x3 (FStar.FiniteSet.Base.union @x2 @x3 @x4))
             (FStar.FiniteSet.Base.union @x2 @x3 @x4)))
           :qid refinement_interpretation_Tm_refine_35eacf0f6f10dd60655f66e2e052c8ca.2)))
        :qid refinement_interpretation_Tm_refine_35eacf0f6f10dd60655f66e2e052c8ca.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_35eacf0f6f10dd60655f66e2e052c8ca))
    :qid refinement_interpretation_Tm_refine_35eacf0f6f10dd60655f66e2e052c8ca))
  :named refinement_interpretation_Tm_refine_35eacf0f6f10dd60655f66e2e052c8ca))
; haseq for Tm_refine_35eacf0f6f10dd60655f66e2e052c8ca
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_35eacf0f6f10dd60655f66e2e052c8ca))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_35eacf0f6f10dd60655f66e2e052c8ca))

; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.union_idempotent_left_fact ==> p pure_result) ==>
;     (forall (a: Prims.eqtype).
;         (* - Could not prove post-condition *)
;         forall (s1: FStar.FiniteSet.Base.set a).
;           (* - Could not prove post-condition *)
;           forall (s2: FStar.FiniteSet.Base.set a).
;             (* - Could not prove post-condition *)
;             FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.union s1
;                   (FStar.FiniteSet.Base.union s1 s2))
;               (FStar.FiniteSet.Base.union s1 s2) /\
;             (forall (pure_result: Prims.unit).
;                 FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.union s1
;                       (FStar.FiniteSet.Base.union s1 s2))
;                   (FStar.FiniteSet.Base.union s1 s2) ==>
;                 FStar.FiniteSet.Base.union s1 (FStar.FiniteSet.Base.union s1 s2) ==
;                 FStar.FiniteSet.Base.union s1 s2)) /\
;     (forall (any_result:
;         (x: Prims.eqtype
;             -> Prims.squash (forall (s1: FStar.FiniteSet.Base.set x)
;                     (s2: FStar.FiniteSet.Base.set x).
;                     FStar.FiniteSet.Base.union s1 (FStar.FiniteSet.Base.union s1 s2) ==
;                     FStar.FiniteSet.Base.union s1 s2)))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype)
;               (s1: FStar.FiniteSet.Base.set x)
;               (s2: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.union s1 (FStar.FiniteSet.Base.union s1 s2) ==
;               FStar.FiniteSet.Base.union s1 s2))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype)
;               (s1: FStar.FiniteSet.Base.set x)
;               (s2: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.union s1 (FStar.FiniteSet.Base.union s1 s2) ==
;               FStar.FiniteSet.Base.union s1 s2)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union_idempotent_left_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(287,2-288,58)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(286,8-286,36); use=FStar.FiniteSet.Base.fst(287,2-288,58)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(286,8-286,36); use=FStar.FiniteSet.Base.fst(287,2-288,58)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(286,8-286,36); use=FStar.FiniteSet.Base.fst(287,2-288,58)
                (FStar.FiniteSet.Base.union_idempotent_left_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(287,2-288,58)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(287,2-288,58)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(287,2-288,58)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(287,2-288,58)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(287,2-288,58)
         (and
          ;; def=FStar.FiniteSet.Base.fst(287,2-288,58); use=FStar.FiniteSet.Base.fst(287,2-288,58)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.eqtype)
             ;; def=FStar.FiniteSet.Base.fst(287,2-288,58); use=FStar.FiniteSet.Base.fst(287,2-288,58)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (FStar.FiniteSet.Base.set @x2))
                ;; def=FStar.FiniteSet.Base.fst(287,2-288,58); use=FStar.FiniteSet.Base.fst(287,2-288,58)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 (FStar.FiniteSet.Base.set @x2))
                   ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(288,7-288,13)
                   (and
                    ;; def=FStar.FiniteSet.Base.fst(288,14-288,58); use=FStar.FiniteSet.Base.fst(288,7-288,13)
                    (or
                     label_3
                     ;; def=FStar.FiniteSet.Base.fst(288,14-288,58); use=FStar.FiniteSet.Base.fst(288,7-288,13)
                     (Valid
                      ;; def=FStar.FiniteSet.Base.fst(288,14-288,58); use=FStar.FiniteSet.Base.fst(288,7-288,13)
                      (FStar.FunctionalExtensionality.feq
                       U_zero
                       U_zero
                       @x2
                       (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                       (FStar.FiniteSet.Base.union @x2 @x3 (FStar.FiniteSet.Base.union @x2 @x3 @x4))
                       (FStar.FiniteSet.Base.union @x2 @x3 @x4))))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(288,7-288,13)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 Prims.unit)
                        ;; def=FStar.FiniteSet.Base.fst(288,14-288,58); use=FStar.FiniteSet.Base.fst(288,7-288,13)
                        (Valid
                         ;; def=FStar.FiniteSet.Base.fst(288,14-288,58); use=FStar.FiniteSet.Base.fst(288,7-288,13)
                         (FStar.FunctionalExtensionality.feq
                          U_zero
                          U_zero
                          @x2
                          (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                          (FStar.FiniteSet.Base.union
                           @x2
                           @x3
                           (FStar.FiniteSet.Base.union @x2 @x3 @x4))
                          (FStar.FiniteSet.Base.union @x2 @x3 @x4))))
                       ;; def=FStar.FiniteSet.Base.fst(287,56-287,93); use=FStar.FiniteSet.Base.fst(288,7-288,58)
                       (or
                        label_4
                        ;; def=FStar.FiniteSet.Base.fst(287,56-287,93); use=FStar.FiniteSet.Base.fst(288,7-288,58)
                        (=
                         (FStar.FiniteSet.Base.union
                          @x2
                          @x3
                          (FStar.FiniteSet.Base.union @x2 @x3 @x4))
                         (FStar.FiniteSet.Base.union @x2 @x3 @x4))))
                      :qid @query.6))))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(287,2-288,58)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Tm_arrow_fbce961bcb12261df88cc0b4138d0828)
             ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(287,2-288,58)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Tm_refine_35eacf0f6f10dd60655f66e2e052c8ca)
                ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(287,2-288,58)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 Tm_refine_35eacf0f6f10dd60655f66e2e052c8ca)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(287,2-288,58)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(287,2-288,58)
                    (ApplyTT @x1 @x4)))
                  :qid @query.9)))
               :qid @query.8)))
            :qid @query.7))))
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

; QUERY ID: (FStar.FiniteSet.Base.union_idempotent_left_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.intersection_idempotent_right_fact (Dummy_sort) Term)
(declare-fun Tm_abs_492f7f3e9210eaed43e5849e99b40522 (Term) Term)
(declare-fun Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308 (Term Term) Term)
(declare-fun Tm_abs_b2acadf15e36de7a6e3ca1b473b193da () Term)
; Equation for FStar.FiniteSet.Base.intersection_idempotent_right_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
     (FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_b2acadf15e36de7a6e3ca1b473b193da))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
      (FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
  :named defn_equation_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
; Equation for FStar.FiniteSet.Base.intersection_idempotent_right_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
      (FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(316,2-317,62); use=FStar.FiniteSet.Base.fsti(316,2-317,62)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(317,4-317,62); use=FStar.FiniteSet.Base.fsti(317,4-317,62)
        (=
         (FStar.FiniteSet.Base.intersection @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3) @x3)
         (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
       :pattern
        ((FStar.FiniteSet.Base.intersection @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3) @x3))
       :qid equation_FStar.FiniteSet.Base.intersection_idempotent_right_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
      (FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0))
    :qid equation_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
  :named equation_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
; interpretation_Tm_abs_492f7f3e9210eaed43e5849e99b40522
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(316,33-317,62); use=FStar.FiniteSet.Base.fsti(316,33-317,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_492f7f3e9210eaed43e5849e99b40522 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_492f7f3e9210eaed43e5849e99b40522 @x1) @x0))
    :qid interpretation_Tm_abs_492f7f3e9210eaed43e5849e99b40522))
  :named interpretation_Tm_abs_492f7f3e9210eaed43e5849e99b40522))
; interpretation_Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(316,33-317,62); use=FStar.FiniteSet.Base.fsti(316,33-317,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308 @x1 @x2) @x0)
     (Prims.eq2
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (FStar.FiniteSet.Base.intersection @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x0) @x0)
      (FStar.FiniteSet.Base.intersection @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308))
  :named interpretation_Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308))
; interpretation_Tm_abs_b2acadf15e36de7a6e3ca1b473b193da
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(316,21-317,62); use=FStar.FiniteSet.Base.fsti(316,21-317,62)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_b2acadf15e36de7a6e3ca1b473b193da @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_492f7f3e9210eaed43e5849e99b40522 @x0)))
    :pattern ((ApplyTT Tm_abs_b2acadf15e36de7a6e3ca1b473b193da @x0))
    :qid interpretation_Tm_abs_b2acadf15e36de7a6e3ca1b473b193da))
  :named interpretation_Tm_abs_b2acadf15e36de7a6e3ca1b473b193da))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_b2acadf15e36de7a6e3ca1b473b193da))
   ;; def=FStar.FiniteSet.Base.fsti(316,2-317,62); use=FStar.FiniteSet.Base.fsti(316,2-317,62)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(317,4-317,62); use=FStar.FiniteSet.Base.fsti(317,4-317,62)
      (=
       (FStar.FiniteSet.Base.intersection @x0 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2) @x2)
       (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
     :pattern
      ((FStar.FiniteSet.Base.intersection @x0 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2) @x2))
     :qid l_quant_interp_598348ac1b29e653a5f11e027abf25d6)))
  :named l_quant_interp_598348ac1b29e653a5f11e027abf25d6))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0))
    :qid typing_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
  :named typing_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
; typing_Tm_abs_492f7f3e9210eaed43e5849e99b40522
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(316,33-317,62); use=FStar.FiniteSet.Base.fsti(316,33-317,62)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_492f7f3e9210eaed43e5849e99b40522 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_492f7f3e9210eaed43e5849e99b40522 @x0))
    :qid typing_Tm_abs_492f7f3e9210eaed43e5849e99b40522))
  :named typing_Tm_abs_492f7f3e9210eaed43e5849e99b40522))
; typing_Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(316,33-317,62); use=FStar.FiniteSet.Base.fsti(316,33-317,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308 @x0 @x1))
    :qid typing_Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308))
  :named typing_Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308))
; typing_Tm_abs_b2acadf15e36de7a6e3ca1b473b193da
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_b2acadf15e36de7a6e3ca1b473b193da Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_b2acadf15e36de7a6e3ca1b473b193da))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_1b5719d89301257bfe5220c0239068bd (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(292,2-293,79); use=FStar.FiniteSet.Base.fst(292,2-293,79)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_1b5719d89301257bfe5220c0239068bd @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1b5719d89301257bfe5220c0239068bd @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1b5719d89301257bfe5220c0239068bd))
  :named refinement_kinding_Tm_refine_1b5719d89301257bfe5220c0239068bd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(292,2-293,79); use=FStar.FiniteSet.Base.fst(292,2-293,79)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1b5719d89301257bfe5220c0239068bd @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(292,2-293,79); use=FStar.FiniteSet.Base.fst(292,2-293,79)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.FiniteSet.Base.set @x2))
          (HasType @x4 (FStar.FiniteSet.Base.set @x2)))
         ;; def=FStar.FiniteSet.Base.fst(292,56-292,114); use=FStar.FiniteSet.Base.fst(292,2-293,79)
         (=
          (FStar.FiniteSet.Base.intersection @x2 (FStar.FiniteSet.Base.intersection @x2 @x3 @x4) @x4)
          (FStar.FiniteSet.Base.intersection @x2 @x3 @x4)))
        :qid refinement_interpretation_Tm_refine_1b5719d89301257bfe5220c0239068bd.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1b5719d89301257bfe5220c0239068bd @x2)))
    :qid refinement_interpretation_Tm_refine_1b5719d89301257bfe5220c0239068bd))
  :named refinement_interpretation_Tm_refine_1b5719d89301257bfe5220c0239068bd))
; haseq for Tm_refine_1b5719d89301257bfe5220c0239068bd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(292,2-293,79); use=FStar.FiniteSet.Base.fst(292,2-293,79)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1b5719d89301257bfe5220c0239068bd @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1b5719d89301257bfe5220c0239068bd @x0))))
    :qid haseqTm_refine_1b5719d89301257bfe5220c0239068bd))
  :named haseqTm_refine_1b5719d89301257bfe5220c0239068bd))
; x: eqtype   -> squash (forall (s1: set x) (s2: set x).           intersection (intersection s1 s2) s2 == intersection s1 s2)
(declare-fun Tm_arrow_513eb347cbea54ab818f8788ede0582e () Term)
; kinding_Tm_arrow_513eb347cbea54ab818f8788ede0582e
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_513eb347cbea54ab818f8788ede0582e (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_513eb347cbea54ab818f8788ede0582e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(292,23-292,29); use=FStar.FiniteSet.Base.fst(292,2-293,79)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_513eb347cbea54ab818f8788ede0582e)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_513eb347cbea54ab818f8788ede0582e))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_513eb347cbea54ab818f8788ede0582e))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_513eb347cbea54ab818f8788ede0582e))
; interpretation_Tm_arrow_513eb347cbea54ab818f8788ede0582e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(292,23-292,29); use=FStar.FiniteSet.Base.fst(292,2-293,79)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_513eb347cbea54ab818f8788ede0582e)
     (and
      ;; def=FStar.FiniteSet.Base.fst(292,23-292,29); use=FStar.FiniteSet.Base.fst(292,2-293,79)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_1b5719d89301257bfe5220c0239068bd @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_513eb347cbea54ab818f8788ede0582e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_513eb347cbea54ab818f8788ede0582e))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_513eb347cbea54ab818f8788ede0582e))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_513eb347cbea54ab818f8788ede0582e))
(declare-fun Tm_refine_8a9c3ea6c246991d26fc5008b4aff856 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_8a9c3ea6c246991d26fc5008b4aff856 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_8a9c3ea6c246991d26fc5008b4aff856))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(292,2-293,79)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_8a9c3ea6c246991d26fc5008b4aff856)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(292,2-293,79)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.eqtype)
         ;; def=FStar.FiniteSet.Base.fst(292,2-293,79); use=FStar.FiniteSet.Base.fst(292,2-293,79)
         (forall ((@x3 Term) (@x4 Term))
          (! (implies
            (and
             (HasType @x3 (FStar.FiniteSet.Base.set @x2))
             (HasType @x4 (FStar.FiniteSet.Base.set @x2)))
            ;; def=FStar.FiniteSet.Base.fst(292,56-292,114); use=FStar.FiniteSet.Base.fst(292,2-293,79)
            (=
             (FStar.FiniteSet.Base.intersection
              @x2
              (FStar.FiniteSet.Base.intersection @x2 @x3 @x4)
              @x4)
             (FStar.FiniteSet.Base.intersection @x2 @x3 @x4)))
           :qid refinement_interpretation_Tm_refine_8a9c3ea6c246991d26fc5008b4aff856.2)))
        :qid refinement_interpretation_Tm_refine_8a9c3ea6c246991d26fc5008b4aff856.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_8a9c3ea6c246991d26fc5008b4aff856))
    :qid refinement_interpretation_Tm_refine_8a9c3ea6c246991d26fc5008b4aff856))
  :named refinement_interpretation_Tm_refine_8a9c3ea6c246991d26fc5008b4aff856))
; haseq for Tm_refine_8a9c3ea6c246991d26fc5008b4aff856
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_8a9c3ea6c246991d26fc5008b4aff856))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_8a9c3ea6c246991d26fc5008b4aff856))

; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.intersection_idempotent_right_fact ==> p pure_result) ==>
;     (forall (a: Prims.eqtype).
;         (* - Could not prove post-condition *)
;         forall (s1: FStar.FiniteSet.Base.set a).
;           (* - Could not prove post-condition *)
;           forall (s2: FStar.FiniteSet.Base.set a).
;             (* - Could not prove post-condition *)
;             FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.intersection (FStar.FiniteSet.Base.intersection
;                       s1
;                       s2)
;                   s2)
;               (FStar.FiniteSet.Base.intersection s1 s2) /\
;             (forall (pure_result: Prims.unit).
;                 FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.intersection (FStar.FiniteSet.Base.intersection
;                           s1
;                           s2)
;                       s2)
;                   (FStar.FiniteSet.Base.intersection s1 s2) ==>
;                 FStar.FiniteSet.Base.intersection (FStar.FiniteSet.Base.intersection s1 s2) s2 ==
;                 FStar.FiniteSet.Base.intersection s1 s2)) /\
;     (forall (any_result:
;         (x: Prims.eqtype
;             -> Prims.squash (forall (s1: FStar.FiniteSet.Base.set x)
;                     (s2: FStar.FiniteSet.Base.set x).
;                     FStar.FiniteSet.Base.intersection (FStar.FiniteSet.Base.intersection s1 s2) s2 ==
;                     FStar.FiniteSet.Base.intersection s1 s2)))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype)
;               (s1: FStar.FiniteSet.Base.set x)
;               (s2: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.intersection (FStar.FiniteSet.Base.intersection s1 s2) s2 ==
;               FStar.FiniteSet.Base.intersection s1 s2))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype)
;               (s1: FStar.FiniteSet.Base.set x)
;               (s2: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.intersection (FStar.FiniteSet.Base.intersection s1 s2) s2 ==
;               FStar.FiniteSet.Base.intersection s1 s2)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intersection_idempotent_right_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(292,2-293,79)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(291,8-291,44); use=FStar.FiniteSet.Base.fst(292,2-293,79)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(291,8-291,44); use=FStar.FiniteSet.Base.fst(292,2-293,79)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(291,8-291,44); use=FStar.FiniteSet.Base.fst(292,2-293,79)
                (FStar.FiniteSet.Base.intersection_idempotent_right_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(292,2-293,79)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(292,2-293,79)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(292,2-293,79)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(292,2-293,79)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(292,2-293,79)
         (and
          ;; def=FStar.FiniteSet.Base.fst(292,2-293,79); use=FStar.FiniteSet.Base.fst(292,2-293,79)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.eqtype)
             ;; def=FStar.FiniteSet.Base.fst(292,2-293,79); use=FStar.FiniteSet.Base.fst(292,2-293,79)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (FStar.FiniteSet.Base.set @x2))
                ;; def=FStar.FiniteSet.Base.fst(292,2-293,79); use=FStar.FiniteSet.Base.fst(292,2-293,79)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 (FStar.FiniteSet.Base.set @x2))
                   ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(293,7-293,13)
                   (and
                    ;; def=FStar.FiniteSet.Base.fst(293,14-293,79); use=FStar.FiniteSet.Base.fst(293,7-293,13)
                    (or
                     label_3
                     ;; def=FStar.FiniteSet.Base.fst(293,14-293,79); use=FStar.FiniteSet.Base.fst(293,7-293,13)
                     (Valid
                      ;; def=FStar.FiniteSet.Base.fst(293,14-293,79); use=FStar.FiniteSet.Base.fst(293,7-293,13)
                      (FStar.FunctionalExtensionality.feq
                       U_zero
                       U_zero
                       @x2
                       (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                       (FStar.FiniteSet.Base.intersection
                        @x2
                        (FStar.FiniteSet.Base.intersection @x2 @x3 @x4)
                        @x4)
                       (FStar.FiniteSet.Base.intersection @x2 @x3 @x4))))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(293,7-293,13)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 Prims.unit)
                        ;; def=FStar.FiniteSet.Base.fst(293,14-293,79); use=FStar.FiniteSet.Base.fst(293,7-293,13)
                        (Valid
                         ;; def=FStar.FiniteSet.Base.fst(293,14-293,79); use=FStar.FiniteSet.Base.fst(293,7-293,13)
                         (FStar.FunctionalExtensionality.feq
                          U_zero
                          U_zero
                          @x2
                          (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                          (FStar.FiniteSet.Base.intersection
                           @x2
                           (FStar.FiniteSet.Base.intersection @x2 @x3 @x4)
                           @x4)
                          (FStar.FiniteSet.Base.intersection @x2 @x3 @x4))))
                       ;; def=FStar.FiniteSet.Base.fst(292,56-292,114); use=FStar.FiniteSet.Base.fst(293,7-293,79)
                       (or
                        label_4
                        ;; def=FStar.FiniteSet.Base.fst(292,56-292,114); use=FStar.FiniteSet.Base.fst(293,7-293,79)
                        (=
                         (FStar.FiniteSet.Base.intersection
                          @x2
                          (FStar.FiniteSet.Base.intersection @x2 @x3 @x4)
                          @x4)
                         (FStar.FiniteSet.Base.intersection @x2 @x3 @x4))))
                      :qid @query.6))))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(292,2-293,79)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Tm_arrow_513eb347cbea54ab818f8788ede0582e)
             ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(292,2-293,79)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Tm_refine_8a9c3ea6c246991d26fc5008b4aff856)
                ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(292,2-293,79)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 Tm_refine_8a9c3ea6c246991d26fc5008b4aff856)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(292,2-293,79)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(292,2-293,79)
                    (ApplyTT @x1 @x4)))
                  :qid @query.9)))
               :qid @query.8)))
            :qid @query.7))))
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

; QUERY ID: (FStar.FiniteSet.Base.intersection_idempotent_right_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.intersection_idempotent_left_fact (Dummy_sort) Term)
(declare-fun Tm_abs_925234d6412dafee6bac6b280228a3ed (Term) Term)
(declare-fun Tm_abs_9854602d628163e48fe0132ebebd2d4c (Term Term) Term)
(declare-fun Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a () Term)
; Equation for FStar.FiniteSet.Base.intersection_idempotent_left_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
     (FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
      (FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
  :named defn_equation_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
; Equation for FStar.FiniteSet.Base.intersection_idempotent_left_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
      (FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(325,2-326,62); use=FStar.FiniteSet.Base.fsti(325,2-326,62)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(326,4-326,62); use=FStar.FiniteSet.Base.fsti(326,4-326,62)
        (=
         (FStar.FiniteSet.Base.intersection @x1 @x2 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3))
         (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
       :pattern
        ((FStar.FiniteSet.Base.intersection @x1 @x2 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.intersection_idempotent_left_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
      (FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0))
    :qid equation_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
  :named equation_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
; interpretation_Tm_abs_925234d6412dafee6bac6b280228a3ed
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(325,33-326,62); use=FStar.FiniteSet.Base.fsti(325,33-326,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_925234d6412dafee6bac6b280228a3ed @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_9854602d628163e48fe0132ebebd2d4c @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_925234d6412dafee6bac6b280228a3ed @x1) @x0))
    :qid interpretation_Tm_abs_925234d6412dafee6bac6b280228a3ed))
  :named interpretation_Tm_abs_925234d6412dafee6bac6b280228a3ed))
; interpretation_Tm_abs_9854602d628163e48fe0132ebebd2d4c
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(325,33-326,62); use=FStar.FiniteSet.Base.fsti(325,33-326,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_9854602d628163e48fe0132ebebd2d4c @x1 @x2) @x0)
     (Prims.eq2
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (FStar.FiniteSet.Base.intersection @x1 @x2 (FStar.FiniteSet.Base.intersection @x1 @x2 @x0))
      (FStar.FiniteSet.Base.intersection @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_9854602d628163e48fe0132ebebd2d4c @x1 @x2) @x0))
    :qid interpretation_Tm_abs_9854602d628163e48fe0132ebebd2d4c))
  :named interpretation_Tm_abs_9854602d628163e48fe0132ebebd2d4c))
; interpretation_Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(325,21-326,62); use=FStar.FiniteSet.Base.fsti(325,21-326,62)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_925234d6412dafee6bac6b280228a3ed @x0)))
    :pattern ((ApplyTT Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a @x0))
    :qid interpretation_Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a))
  :named interpretation_Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a))
   ;; def=FStar.FiniteSet.Base.fsti(325,2-326,62); use=FStar.FiniteSet.Base.fsti(325,2-326,62)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(326,4-326,62); use=FStar.FiniteSet.Base.fsti(326,4-326,62)
      (=
       (FStar.FiniteSet.Base.intersection @x0 @x1 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2))
       (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
     :pattern
      ((FStar.FiniteSet.Base.intersection @x0 @x1 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
     :qid l_quant_interp_c2a1e262f8330a6354ab328706278f01)))
  :named l_quant_interp_c2a1e262f8330a6354ab328706278f01))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0))
    :qid typing_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
  :named typing_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
; typing_Tm_abs_925234d6412dafee6bac6b280228a3ed
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(325,33-326,62); use=FStar.FiniteSet.Base.fsti(325,33-326,62)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_925234d6412dafee6bac6b280228a3ed @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_925234d6412dafee6bac6b280228a3ed @x0))
    :qid typing_Tm_abs_925234d6412dafee6bac6b280228a3ed))
  :named typing_Tm_abs_925234d6412dafee6bac6b280228a3ed))
; typing_Tm_abs_9854602d628163e48fe0132ebebd2d4c
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(325,33-326,62); use=FStar.FiniteSet.Base.fsti(325,33-326,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_9854602d628163e48fe0132ebebd2d4c @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_9854602d628163e48fe0132ebebd2d4c @x0 @x1))
    :qid typing_Tm_abs_9854602d628163e48fe0132ebebd2d4c))
  :named typing_Tm_abs_9854602d628163e48fe0132ebebd2d4c))
; typing_Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(297,2-298,79); use=FStar.FiniteSet.Base.fst(297,2-298,79)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e))
  :named refinement_kinding_Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(297,2-298,79); use=FStar.FiniteSet.Base.fst(297,2-298,79)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(297,2-298,79); use=FStar.FiniteSet.Base.fst(297,2-298,79)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.FiniteSet.Base.set @x2))
          (HasType @x4 (FStar.FiniteSet.Base.set @x2)))
         ;; def=FStar.FiniteSet.Base.fst(297,56-297,114); use=FStar.FiniteSet.Base.fst(297,2-298,79)
         (=
          (FStar.FiniteSet.Base.intersection @x2 @x3 (FStar.FiniteSet.Base.intersection @x2 @x3 @x4))
          (FStar.FiniteSet.Base.intersection @x2 @x3 @x4)))
        :qid refinement_interpretation_Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e @x2)))
    :qid refinement_interpretation_Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e))
  :named refinement_interpretation_Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e))
; haseq for Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(297,2-298,79); use=FStar.FiniteSet.Base.fst(297,2-298,79)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e @x0))))
    :qid haseqTm_refine_fa8ec8fefccb08aefdbffcf0f99c898e))
  :named haseqTm_refine_fa8ec8fefccb08aefdbffcf0f99c898e))
; x: eqtype   -> squash (forall (s1: set x) (s2: set x).           intersection s1 (intersection s1 s2) == intersection s1 s2)
(declare-fun Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1 () Term)
; kinding_Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(297,23-297,29); use=FStar.FiniteSet.Base.fst(297,2-298,79)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1))
; interpretation_Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(297,23-297,29); use=FStar.FiniteSet.Base.fst(297,2-298,79)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1)
     (and
      ;; def=FStar.FiniteSet.Base.fst(297,23-297,29); use=FStar.FiniteSet.Base.fst(297,2-298,79)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_fa8ec8fefccb08aefdbffcf0f99c898e @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1))
(declare-fun Tm_refine_818b93018f3201c1dc2795c98556916c () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_818b93018f3201c1dc2795c98556916c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_818b93018f3201c1dc2795c98556916c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(297,2-298,79)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_818b93018f3201c1dc2795c98556916c)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(297,2-298,79)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.eqtype)
         ;; def=FStar.FiniteSet.Base.fst(297,2-298,79); use=FStar.FiniteSet.Base.fst(297,2-298,79)
         (forall ((@x3 Term) (@x4 Term))
          (! (implies
            (and
             (HasType @x3 (FStar.FiniteSet.Base.set @x2))
             (HasType @x4 (FStar.FiniteSet.Base.set @x2)))
            ;; def=FStar.FiniteSet.Base.fst(297,56-297,114); use=FStar.FiniteSet.Base.fst(297,2-298,79)
            (=
             (FStar.FiniteSet.Base.intersection
              @x2
              @x3
              (FStar.FiniteSet.Base.intersection @x2 @x3 @x4))
             (FStar.FiniteSet.Base.intersection @x2 @x3 @x4)))
           :qid refinement_interpretation_Tm_refine_818b93018f3201c1dc2795c98556916c.2)))
        :qid refinement_interpretation_Tm_refine_818b93018f3201c1dc2795c98556916c.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_818b93018f3201c1dc2795c98556916c))
    :qid refinement_interpretation_Tm_refine_818b93018f3201c1dc2795c98556916c))
  :named refinement_interpretation_Tm_refine_818b93018f3201c1dc2795c98556916c))
; haseq for Tm_refine_818b93018f3201c1dc2795c98556916c
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_818b93018f3201c1dc2795c98556916c))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_818b93018f3201c1dc2795c98556916c))

; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.intersection_idempotent_left_fact ==> p pure_result) ==>
;     (forall (a: Prims.eqtype).
;         (* - Could not prove post-condition *)
;         forall (s1: FStar.FiniteSet.Base.set a).
;           (* - Could not prove post-condition *)
;           forall (s2: FStar.FiniteSet.Base.set a).
;             (* - Could not prove post-condition *)
;             FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.intersection s1
;                   (FStar.FiniteSet.Base.intersection s1 s2))
;               (FStar.FiniteSet.Base.intersection s1 s2) /\
;             (forall (pure_result: Prims.unit).
;                 FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.intersection s1
;                       (FStar.FiniteSet.Base.intersection s1 s2))
;                   (FStar.FiniteSet.Base.intersection s1 s2) ==>
;                 FStar.FiniteSet.Base.intersection s1 (FStar.FiniteSet.Base.intersection s1 s2) ==
;                 FStar.FiniteSet.Base.intersection s1 s2)) /\
;     (forall (any_result:
;         (x: Prims.eqtype
;             -> Prims.squash (forall (s1: FStar.FiniteSet.Base.set x)
;                     (s2: FStar.FiniteSet.Base.set x).
;                     FStar.FiniteSet.Base.intersection s1 (FStar.FiniteSet.Base.intersection s1 s2) ==
;                     FStar.FiniteSet.Base.intersection s1 s2)))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype)
;               (s1: FStar.FiniteSet.Base.set x)
;               (s2: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.intersection s1 (FStar.FiniteSet.Base.intersection s1 s2) ==
;               FStar.FiniteSet.Base.intersection s1 s2))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype)
;               (s1: FStar.FiniteSet.Base.set x)
;               (s2: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.intersection s1 (FStar.FiniteSet.Base.intersection s1 s2) ==
;               FStar.FiniteSet.Base.intersection s1 s2)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intersection_idempotent_left_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(297,2-298,79)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(296,8-296,43); use=FStar.FiniteSet.Base.fst(297,2-298,79)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(296,8-296,43); use=FStar.FiniteSet.Base.fst(297,2-298,79)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(296,8-296,43); use=FStar.FiniteSet.Base.fst(297,2-298,79)
                (FStar.FiniteSet.Base.intersection_idempotent_left_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(297,2-298,79)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(297,2-298,79)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(297,2-298,79)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(297,2-298,79)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(297,2-298,79)
         (and
          ;; def=FStar.FiniteSet.Base.fst(297,2-298,79); use=FStar.FiniteSet.Base.fst(297,2-298,79)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.eqtype)
             ;; def=FStar.FiniteSet.Base.fst(297,2-298,79); use=FStar.FiniteSet.Base.fst(297,2-298,79)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (FStar.FiniteSet.Base.set @x2))
                ;; def=FStar.FiniteSet.Base.fst(297,2-298,79); use=FStar.FiniteSet.Base.fst(297,2-298,79)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 (FStar.FiniteSet.Base.set @x2))
                   ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(298,7-298,13)
                   (and
                    ;; def=FStar.FiniteSet.Base.fst(298,14-298,79); use=FStar.FiniteSet.Base.fst(298,7-298,13)
                    (or
                     label_3
                     ;; def=FStar.FiniteSet.Base.fst(298,14-298,79); use=FStar.FiniteSet.Base.fst(298,7-298,13)
                     (Valid
                      ;; def=FStar.FiniteSet.Base.fst(298,14-298,79); use=FStar.FiniteSet.Base.fst(298,7-298,13)
                      (FStar.FunctionalExtensionality.feq
                       U_zero
                       U_zero
                       @x2
                       (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                       (FStar.FiniteSet.Base.intersection
                        @x2
                        @x3
                        (FStar.FiniteSet.Base.intersection @x2 @x3 @x4))
                       (FStar.FiniteSet.Base.intersection @x2 @x3 @x4))))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(298,7-298,13)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 Prims.unit)
                        ;; def=FStar.FiniteSet.Base.fst(298,14-298,79); use=FStar.FiniteSet.Base.fst(298,7-298,13)
                        (Valid
                         ;; def=FStar.FiniteSet.Base.fst(298,14-298,79); use=FStar.FiniteSet.Base.fst(298,7-298,13)
                         (FStar.FunctionalExtensionality.feq
                          U_zero
                          U_zero
                          @x2
                          (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x2)
                          (FStar.FiniteSet.Base.intersection
                           @x2
                           @x3
                           (FStar.FiniteSet.Base.intersection @x2 @x3 @x4))
                          (FStar.FiniteSet.Base.intersection @x2 @x3 @x4))))
                       ;; def=FStar.FiniteSet.Base.fst(297,56-297,114); use=FStar.FiniteSet.Base.fst(298,7-298,79)
                       (or
                        label_4
                        ;; def=FStar.FiniteSet.Base.fst(297,56-297,114); use=FStar.FiniteSet.Base.fst(298,7-298,79)
                        (=
                         (FStar.FiniteSet.Base.intersection
                          @x2
                          @x3
                          (FStar.FiniteSet.Base.intersection @x2 @x3 @x4))
                         (FStar.FiniteSet.Base.intersection @x2 @x3 @x4))))
                      :qid @query.6))))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(297,2-298,79)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Tm_arrow_0e0d69a0984a1f319a770fa9fd4bb6e1)
             ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(297,2-298,79)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Tm_refine_818b93018f3201c1dc2795c98556916c)
                ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(297,2-298,79)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 Tm_refine_818b93018f3201c1dc2795c98556916c)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(297,2-298,79)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(297,2-298,79)
                    (ApplyTT @x1 @x4)))
                  :qid @query.9)))
               :qid @query.8)))
            :qid @query.7))))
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

; QUERY ID: (FStar.FiniteSet.Base.intersection_idempotent_left_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; xs1 : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_1 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_1
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_1))
; xs2 : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_2 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_2
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_2))
; xs3 : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_3 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_3
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_3))
; Uninterpreted function symbol for impure function
(declare-fun
 FStar.FiniteSet.Base.union_of_disjoint_nonrepeating_lists_length_lemma
 (Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun FStar.FiniteSet.Base.union_of_disjoint_nonrepeating_lists_length_lemma@tok () Term)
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
(declare-fun Tm_refine_5dc91fb4dfd606b44a989668a3839d16 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(307,2-309,111)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5dc91fb4dfd606b44a989668a3839d16 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5dc91fb4dfd606b44a989668a3839d16 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5dc91fb4dfd606b44a989668a3839d16))
  :named refinement_kinding_Tm_refine_5dc91fb4dfd606b44a989668a3839d16))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(307,2-309,111)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5dc91fb4dfd606b44a989668a3839d16 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(221,17-221,38); use=FStar.FiniteSet.Base.fst(307,2-309,111)
      (BoxBool_proj_0
       (FStar.FiniteSet.Base.list_nonrepeating x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))
      ;; def=FStar.FiniteSet.Base.fst(222,18-222,52); use=FStar.FiniteSet.Base.fst(307,2-309,111)
      (=
       (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)
       (Prims.op_Subtraction
        (FStar.List.Tot.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_b7e5de572d8603e64ece0cd9fa03750b_3)
        (BoxInt 1)))
      ;; def=FStar.FiniteSet.Base.fst(223,18-223,71); use=FStar.FiniteSet.Base.fst(307,2-309,111)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.FiniteSet.Base.fst(223,29-223,70); use=FStar.FiniteSet.Base.fst(307,2-309,111)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(223,29-223,42); use=FStar.FiniteSet.Base.fst(307,2-309,111)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x1))
          ;; def=FStar.FiniteSet.Base.fst(223,48-223,70); use=FStar.FiniteSet.Base.fst(307,2-309,111)
          (and
           ;; def=FStar.FiniteSet.Base.fst(223,48-223,60); use=FStar.FiniteSet.Base.fst(307,2-309,111)
           (BoxBool_proj_0
            (FStar.List.Tot.Base.mem
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x3
             x_b7e5de572d8603e64ece0cd9fa03750b_3))
           ;; def=FStar.FiniteSet.Base.fst(223,64-223,70); use=FStar.FiniteSet.Base.fst(307,2-309,111)
           (not (= @x3 @x2)))))
        :qid refinement_interpretation_Tm_refine_5dc91fb4dfd606b44a989668a3839d16.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5dc91fb4dfd606b44a989668a3839d16 @x2)))
    :qid refinement_interpretation_Tm_refine_5dc91fb4dfd606b44a989668a3839d16))
  :named refinement_interpretation_Tm_refine_5dc91fb4dfd606b44a989668a3839d16))
; haseq for Tm_refine_5dc91fb4dfd606b44a989668a3839d16
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(221,2-223,73); use=FStar.FiniteSet.Base.fst(307,2-309,111)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5dc91fb4dfd606b44a989668a3839d16 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5dc91fb4dfd606b44a989668a3839d16 @x0))))
    :qid haseqTm_refine_5dc91fb4dfd606b44a989668a3839d16))
  :named haseqTm_refine_5dc91fb4dfd606b44a989668a3839d16))
(declare-fun Tm_refine_c5c3ff7e9aa1d2515c302e6289264f9f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(300,60-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c5c3ff7e9aa1d2515c302e6289264f9f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c5c3ff7e9aa1d2515c302e6289264f9f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c5c3ff7e9aa1d2515c302e6289264f9f))
  :named refinement_kinding_Tm_refine_c5c3ff7e9aa1d2515c302e6289264f9f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(300,60-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c5c3ff7e9aa1d2515c302e6289264f9f @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.FiniteSet.Base.fst(300,60-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
      ;; def=FStar.FiniteSet.Base.fst(300,60-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
      (or
       ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
       (Valid
        ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
        (Prims.precedes
         U_zero
         U_zero
         (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
         (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
         @x2
         x_b7e5de572d8603e64ece0cd9fa03750b_1))
       ;; def=FStar.FiniteSet.Base.fst(300,72-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
       (and
        ;; def=FStar.FiniteSet.Base.fst(300,72-300,75); use=FStar.FiniteSet.Base.fst(309,16-309,65)
        (Valid
         ;; def=FStar.FiniteSet.Base.fst(300,72-300,75); use=FStar.FiniteSet.Base.fst(309,16-309,65)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          @x2
          x_b7e5de572d8603e64ece0cd9fa03750b_1))
        ;; def=FStar.FiniteSet.Base.fst(300,86-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
        (or
         ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
         (Valid
          ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
          (Prims.precedes
           U_zero
           U_zero
           (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           x_b7e5de572d8603e64ece0cd9fa03750b_2
           x_b7e5de572d8603e64ece0cd9fa03750b_2))
         ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
         (Valid
          ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
          (Prims.precedes
           U_zero
           U_zero
           (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x1
           x_b7e5de572d8603e64ece0cd9fa03750b_3)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c5c3ff7e9aa1d2515c302e6289264f9f @x2)))
    :qid refinement_interpretation_Tm_refine_c5c3ff7e9aa1d2515c302e6289264f9f))
  :named refinement_interpretation_Tm_refine_c5c3ff7e9aa1d2515c302e6289264f9f))
; haseq for Tm_refine_c5c3ff7e9aa1d2515c302e6289264f9f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(300,60-309,111); use=FStar.FiniteSet.Base.fst(309,16-309,65)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c5c3ff7e9aa1d2515c302e6289264f9f @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c5c3ff7e9aa1d2515c302e6289264f9f @x0))))
    :qid haseqTm_refine_c5c3ff7e9aa1d2515c302e6289264f9f))
  :named haseqTm_refine_c5c3ff7e9aa1d2515c302e6289264f9f))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.FiniteSet.Base.list_nonrepeating xs1 /\ FStar.FiniteSet.Base.list_nonrepeating xs2 /\
;   FStar.FiniteSet.Base.list_nonrepeating xs3 /\
;   (forall (x: a). ~(FStar.List.Tot.Base.mem x xs1 /\ FStar.List.Tot.Base.mem x xs2)) /\
;   (forall (x: a).
;       FStar.List.Tot.Base.mem x xs3 <==>
;       FStar.List.Tot.Base.mem x xs1 \/ FStar.List.Tot.Base.mem x xs2) /\
;   (forall (pure_result: Prims.unit).
;       FStar.List.Tot.Base.length xs3 =
;       FStar.List.Tot.Base.length xs1 + FStar.List.Tot.Base.length xs2 ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? xs1) /\ ~(Cons? xs1) ==> Prims.l_False) /\
;       (xs1 == [] ==>
;         FStar.FiniteSet.Base.list_nonrepeating xs2 /\ FStar.FiniteSet.Base.list_nonrepeating xs3 /\
;         (forall (x: a). FStar.List.Tot.Base.mem x xs2 <==> FStar.List.Tot.Base.mem x xs3) /\
;         (forall (pure_result: Prims.unit).
;             FStar.List.Tot.Base.length xs2 = FStar.List.Tot.Base.length xs3 ==> k pure_result)) /\
;       (~(Nil? xs1) ==>
;         (forall (b: a) (b: Prims.list a).
;             xs1 == b :: b ==>
;             FStar.List.Tot.Base.mem b xs3 /\ FStar.FiniteSet.Base.list_nonrepeating xs3 /\
;             (forall (any_result: Prims.list a).
;                 xs3 == any_result ==>
;                 (forall (any_result:
;                     xs':
;                     Prims.list a
;                       { FStar.FiniteSet.Base.list_nonrepeating xs' /\
;                         FStar.List.Tot.Base.length xs' = FStar.List.Tot.Base.length xs3 - 1 /\
;                         (forall (y: a).
;                             FStar.List.Tot.Base.mem y xs' <==>
;                             FStar.List.Tot.Base.mem y xs3 /\ y <> b) }).
;                     FStar.FiniteSet.Base.remove_from_nonrepeating_list b xs3 == any_result ==>
;                     (FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.remove_from_nonrepeating_list
;                             b
;                             xs3) /\
;                       FStar.List.Tot.Base.length (FStar.FiniteSet.Base.remove_from_nonrepeating_list
;                             b
;                             xs3) =
;                       FStar.List.Tot.Base.length xs3 - 1 /\
;                       (forall (y: a).
;                           FStar.List.Tot.Base.mem y
;                             (FStar.FiniteSet.Base.remove_from_nonrepeating_list b xs3) <==>
;                           FStar.List.Tot.Base.mem y xs3 /\ y <> b) ==>
;                       a << a \/
;                       (b << xs1 \/
;                         b === xs1 /\
;                         (xs2 << xs2 \/
;                           FStar.FiniteSet.Base.remove_from_nonrepeating_list b xs3 << xs3))) /\
;                     (forall (return_val:
;                         xs3:
;                         Prims.list a
;                           {a << a \/ (b << xs1 \/ b === xs1 /\ (xs2 << xs2 \/ xs3 << xs3))}).
;                         return_val == FStar.FiniteSet.Base.remove_from_nonrepeating_list b xs3 ==>
;                         FStar.FiniteSet.Base.remove_from_nonrepeating_list b xs3 == return_val ==>
;                         FStar.FiniteSet.Base.list_nonrepeating b /\
;                         FStar.FiniteSet.Base.list_nonrepeating xs2 /\
;                         FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.remove_from_nonrepeating_list
;                               b
;                               xs3) /\
;                         (forall (x: a).
;                             ~(FStar.List.Tot.Base.mem x b /\ FStar.List.Tot.Base.mem x xs2)) /\
;                         (forall (x: a).
;                             FStar.List.Tot.Base.mem x
;                               (FStar.FiniteSet.Base.remove_from_nonrepeating_list b xs3) <==>
;                             FStar.List.Tot.Base.mem x b \/ FStar.List.Tot.Base.mem x xs2) /\
;                         (forall (pure_result: Prims.unit).
;                             FStar.List.Tot.Base.length (FStar.FiniteSet.Base.remove_from_nonrepeating_list
;                                   b
;                                   xs3) =
;                             FStar.List.Tot.Base.length b + FStar.List.Tot.Base.length xs2 ==>
;                             k pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec union_of_disjoint_nonrepeating_lists_length_lemma’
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
   ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(307,2-309,111)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.FiniteSet.Base.fst(301,20-301,41); use=FStar.FiniteSet.Base.fst(307,2-309,111)
       (BoxBool_proj_0
        (FStar.FiniteSet.Base.list_nonrepeating
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_b7e5de572d8603e64ece0cd9fa03750b_1))
       ;; def=FStar.FiniteSet.Base.fst(302,21-302,42); use=FStar.FiniteSet.Base.fst(307,2-309,111)
       (BoxBool_proj_0
        (FStar.FiniteSet.Base.list_nonrepeating
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_b7e5de572d8603e64ece0cd9fa03750b_2))
       ;; def=FStar.FiniteSet.Base.fst(303,21-303,42); use=FStar.FiniteSet.Base.fst(307,2-309,111)
       (BoxBool_proj_0
        (FStar.FiniteSet.Base.list_nonrepeating
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_b7e5de572d8603e64ece0cd9fa03750b_3))
       ;; def=FStar.FiniteSet.Base.fst(304,21-304,66); use=FStar.FiniteSet.Base.fst(307,2-309,111)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
          ;; def=FStar.FiniteSet.Base.fst(304,32-304,65); use=FStar.FiniteSet.Base.fst(307,2-309,111)
          (not
           ;; def=FStar.FiniteSet.Base.fst(304,33-304,65); use=FStar.FiniteSet.Base.fst(307,2-309,111)
           (and
            ;; def=FStar.FiniteSet.Base.fst(304,34-304,47); use=FStar.FiniteSet.Base.fst(307,2-309,111)
            (BoxBool_proj_0
             (FStar.List.Tot.Base.mem
              x_9cd1733a5204f989dbb2f01d5984df93_0
              @x1
              x_b7e5de572d8603e64ece0cd9fa03750b_1))
            ;; def=FStar.FiniteSet.Base.fst(304,51-304,64); use=FStar.FiniteSet.Base.fst(307,2-309,111)
            (BoxBool_proj_0
             (FStar.List.Tot.Base.mem
              x_9cd1733a5204f989dbb2f01d5984df93_0
              @x1
              x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
         :qid @query.1))
       ;; def=FStar.FiniteSet.Base.fst(305,21-305,82); use=FStar.FiniteSet.Base.fst(307,2-309,111)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
          ;; def=FStar.FiniteSet.Base.fst(305,32-305,81); use=FStar.FiniteSet.Base.fst(307,2-309,111)
          (iff
           ;; def=FStar.FiniteSet.Base.fst(305,32-305,45); use=FStar.FiniteSet.Base.fst(307,2-309,111)
           (BoxBool_proj_0
            (FStar.List.Tot.Base.mem
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x1
             x_b7e5de572d8603e64ece0cd9fa03750b_3))
           ;; def=FStar.FiniteSet.Base.fst(305,51-305,81); use=FStar.FiniteSet.Base.fst(307,2-309,111)
           (or
            ;; def=FStar.FiniteSet.Base.fst(305,51-305,64); use=FStar.FiniteSet.Base.fst(307,2-309,111)
            (BoxBool_proj_0
             (FStar.List.Tot.Base.mem
              x_9cd1733a5204f989dbb2f01d5984df93_0
              @x1
              x_b7e5de572d8603e64ece0cd9fa03750b_1))
            ;; def=FStar.FiniteSet.Base.fst(305,68-305,81); use=FStar.FiniteSet.Base.fst(307,2-309,111)
            (BoxBool_proj_0
             (FStar.List.Tot.Base.mem
              x_9cd1733a5204f989dbb2f01d5984df93_0
              @x1
              x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
         :qid @query.2))
       ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(307,2-309,111)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.FiniteSet.Base.fst(306,18-306,66); use=FStar.FiniteSet.Base.fst(307,2-309,111)
           (or
            label_2
            ;; def=FStar.FiniteSet.Base.fst(306,18-306,66); use=FStar.FiniteSet.Base.fst(307,2-309,111)
            (=
             (FStar.List.Tot.Base.length
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_b7e5de572d8603e64ece0cd9fa03750b_3)
             (Prims.op_Addition
              (FStar.List.Tot.Base.length
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_1)
              (FStar.List.Tot.Base.length
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_2)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(307,2-309,111)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(307,2-309,111)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(307,2-309,111)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(307,2-309,111)
            (ApplyTT @x0 @x1)))
         :qid @query.3)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.FiniteSet.Base.fst(307,2-309,111)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.FiniteSet.Base.fst(307,2-309,111)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.FiniteSet.Base.fst(307,2-309,111)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.FiniteSet.Base.fst(307,2-309,111)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(307,2-309,111)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.FiniteSet.Base.fst(307,2-309,111)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.5)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(307,2-309,111)
         (and
          (implies
           ;; def=FStar.FiniteSet.Base.fst(300,72-300,75); use=FStar.FiniteSet.Base.fst(307,8-307,11)
           (and
            ;; def=FStar.FiniteSet.Base.fst(300,72-300,75); use=FStar.FiniteSet.Base.fst(307,8-307,11)
            (not
             ;; def=FStar.FiniteSet.Base.fst(300,72-300,75); use=FStar.FiniteSet.Base.fst(307,8-307,11)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_1)))
            ;; def=FStar.FiniteSet.Base.fst(300,72-300,75); use=FStar.FiniteSet.Base.fst(307,8-307,11)
            (not
             ;; def=FStar.FiniteSet.Base.fst(300,72-300,75); use=FStar.FiniteSet.Base.fst(307,8-307,11)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_1))))
           label_3)
          (implies
           ;; def=FStar.FiniteSet.Base.fst(300,72-308,6); use=FStar.FiniteSet.Base.fst(307,8-308,6)
           (=
            x_b7e5de572d8603e64ece0cd9fa03750b_1
            (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
           ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(308,10-308,64)
           (and
            ;; def=FStar.FiniteSet.Base.fst(228,18-228,38); use=FStar.FiniteSet.Base.fst(308,10-308,64)
            (or
             label_4
             ;; def=FStar.FiniteSet.Base.fst(228,18-228,38); use=FStar.FiniteSet.Base.fst(308,10-308,64)
             (BoxBool_proj_0
              (FStar.FiniteSet.Base.list_nonrepeating
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_2)))
            ;; def=FStar.FiniteSet.Base.fst(228,42-228,62); use=FStar.FiniteSet.Base.fst(308,10-308,64)
            (or
             label_5
             ;; def=FStar.FiniteSet.Base.fst(228,42-228,62); use=FStar.FiniteSet.Base.fst(308,10-308,64)
             (BoxBool_proj_0
              (FStar.FiniteSet.Base.list_nonrepeating
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_b7e5de572d8603e64ece0cd9fa03750b_3)))
            ;; def=FStar.FiniteSet.Base.fst(228,66-228,108); use=FStar.FiniteSet.Base.fst(308,10-308,64)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
               ;; def=FStar.FiniteSet.Base.fst(228,77-228,107); use=FStar.FiniteSet.Base.fst(308,10-308,64)
               (or
                label_6
                ;; def=FStar.FiniteSet.Base.fst(228,77-228,107); use=FStar.FiniteSet.Base.fst(308,10-308,64)
                (iff
                 ;; def=FStar.FiniteSet.Base.fst(228,77-228,89); use=FStar.FiniteSet.Base.fst(308,10-308,64)
                 (BoxBool_proj_0
                  (FStar.List.Tot.Base.mem
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   @x2
                   x_b7e5de572d8603e64ece0cd9fa03750b_2))
                 ;; def=FStar.FiniteSet.Base.fst(228,95-228,107); use=FStar.FiniteSet.Base.fst(308,10-308,64)
                 (BoxBool_proj_0
                  (FStar.List.Tot.Base.mem
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   @x2
                   x_b7e5de572d8603e64ece0cd9fa03750b_3)))))
              :qid @query.6))
            ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(308,10-308,64)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.unit)
                ;; def=FStar.FiniteSet.Base.fst(229,18-229,47); use=FStar.FiniteSet.Base.fst(308,10-308,64)
                (=
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_b7e5de572d8603e64ece0cd9fa03750b_2)
                 (FStar.List.Tot.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_b7e5de572d8603e64ece0cd9fa03750b_3)))
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(308,10-308,64)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(308,10-308,64)
                (ApplyTT @x1 @x2)))
              :qid @query.7))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.FiniteSet.Base.fst(307,2-309,111)
           (not
            ;; def=FStar.FiniteSet.Base.fst(300,72-300,75); use=FStar.FiniteSet.Base.fst(307,8-307,11)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_b7e5de572d8603e64ece0cd9fa03750b_1)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(307,2-309,111)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
              ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(307,2-309,111)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                  ;; def=FStar.FiniteSet.Base.fst(300,72-309,12); use=FStar.FiniteSet.Base.fst(307,8-309,12)
                  (=
                   x_b7e5de572d8603e64ece0cd9fa03750b_1
                   (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(307,2-309,111)
                 (and
                  ;; def=FStar.FiniteSet.Base.fst(220,70-220,82); use=FStar.FiniteSet.Base.fst(309,107-309,110)
                  (or
                   label_7
                   ;; def=FStar.FiniteSet.Base.fst(220,70-220,82); use=FStar.FiniteSet.Base.fst(309,107-309,110)
                   (BoxBool_proj_0
                    (FStar.List.Tot.Base.mem
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     @x2
                     x_b7e5de572d8603e64ece0cd9fa03750b_3)))
                  ;; def=FStar.FiniteSet.Base.fst(220,86-220,106); use=FStar.FiniteSet.Base.fst(309,107-309,110)
                  (or
                   label_8
                   ;; def=FStar.FiniteSet.Base.fst(220,86-220,106); use=FStar.FiniteSet.Base.fst(309,107-309,110)
                   (BoxBool_proj_0
                    (FStar.FiniteSet.Base.list_nonrepeating
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_b7e5de572d8603e64ece0cd9fa03750b_3)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(307,2-309,111)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                      ;; def=FStar.FiniteSet.Base.fst(220,59-300,103); use=FStar.FiniteSet.Base.fst(307,2-309,111)
                      (= x_b7e5de572d8603e64ece0cd9fa03750b_3 @x4))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(307,2-309,111)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Tm_refine_5dc91fb4dfd606b44a989668a3839d16 @x2))
                         ;; def=FStar.FiniteSet.Base.fst(300,60-309,111); use=FStar.FiniteSet.Base.fst(307,2-309,111)
                         (=
                          (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           @x2
                           x_b7e5de572d8603e64ece0cd9fa03750b_3)
                          @x5))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(307,2-309,111)
                        (and
                         (implies
                          ;; def=FStar.FiniteSet.Base.fst(221,17-223,71); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                          (and
                           ;; def=FStar.FiniteSet.Base.fst(221,17-221,38); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                           (BoxBool_proj_0
                            (FStar.FiniteSet.Base.list_nonrepeating
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              @x2
                              x_b7e5de572d8603e64ece0cd9fa03750b_3)))
                           ;; def=FStar.FiniteSet.Base.fst(222,18-222,52); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                           (=
                            (FStar.List.Tot.Base.length
                             U_zero
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              @x2
                              x_b7e5de572d8603e64ece0cd9fa03750b_3))
                            (Prims.op_Subtraction
                             (FStar.List.Tot.Base.length
                              U_zero
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_b7e5de572d8603e64ece0cd9fa03750b_3)
                             (BoxInt 1)))
                           ;; def=FStar.FiniteSet.Base.fst(223,18-223,71); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                           (forall ((@x6 Term))
                            (! (implies
                              (HasType @x6 x_9cd1733a5204f989dbb2f01d5984df93_0)
                              ;; def=FStar.FiniteSet.Base.fst(223,29-223,70); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                              (iff
                               ;; def=FStar.FiniteSet.Base.fst(223,29-223,42); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                               (BoxBool_proj_0
                                (FStar.List.Tot.Base.mem
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 @x6
                                 (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x2
                                  x_b7e5de572d8603e64ece0cd9fa03750b_3)))
                               ;; def=FStar.FiniteSet.Base.fst(223,48-223,70); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                               (and
                                ;; def=FStar.FiniteSet.Base.fst(223,48-223,60); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                                (BoxBool_proj_0
                                 (FStar.List.Tot.Base.mem
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x6
                                  x_b7e5de572d8603e64ece0cd9fa03750b_3))
                                ;; def=FStar.FiniteSet.Base.fst(223,64-223,70); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                                (not (= @x6 @x2)))))
                             :qid @query.12)))
                          ;; def=FStar.FiniteSet.Base.fst(300,60-309,111); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                          (or
                           label_9
                           ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                           (Valid
                            ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                            (Prims.precedes
                             (U_succ U_zero)
                             (U_succ U_zero)
                             Prims.eqtype
                             Prims.eqtype
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             x_9cd1733a5204f989dbb2f01d5984df93_0))
                           ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                           (Valid
                            ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                            (Prims.precedes
                             U_zero
                             U_zero
                             (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                             (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                             @x3
                             x_b7e5de572d8603e64ece0cd9fa03750b_1))
                           ;; def=FStar.FiniteSet.Base.fst(300,72-309,111); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                           (and
                            ;; def=FStar.FiniteSet.Base.fst(300,72-300,75); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                            (Valid
                             ;; def=FStar.FiniteSet.Base.fst(300,72-300,75); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                             (Prims.op_Equals_Equals_Equals
                              U_zero
                              (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                              (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                              @x3
                              x_b7e5de572d8603e64ece0cd9fa03750b_1))
                            ;; def=FStar.FiniteSet.Base.fst(300,86-309,111); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                            (or
                             ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                             (Valid
                              ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               x_b7e5de572d8603e64ece0cd9fa03750b_2
                               x_b7e5de572d8603e64ece0cd9fa03750b_2))
                             ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                             (Valid
                              ;; def=FStar.FiniteSet.Base.fst(307,2-309,111); use=FStar.FiniteSet.Base.fst(309,73-309,111)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                @x2
                                x_b7e5de572d8603e64ece0cd9fa03750b_3)
                               x_b7e5de572d8603e64ece0cd9fa03750b_3))))))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.FiniteSet.Base.fst(307,2-309,111)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 (Tm_refine_c5c3ff7e9aa1d2515c302e6289264f9f @x3))
                             ;; def=Prims.fst(322,26-322,41); use=FStar.FiniteSet.Base.fst(307,2-309,111)
                             (=
                              @x6
                              (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               @x2
                               x_b7e5de572d8603e64ece0cd9fa03750b_3))
                             ;; def=FStar.FiniteSet.Base.fst(300,100-309,111); use=FStar.FiniteSet.Base.fst(307,2-309,111)
                             (=
                              (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               @x2
                               x_b7e5de572d8603e64ece0cd9fa03750b_3)
                              @x6))
                            ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                            (and
                             ;; def=FStar.FiniteSet.Base.fst(301,20-301,41); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                             (or
                              label_10
                              ;; def=FStar.FiniteSet.Base.fst(301,20-301,41); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                              (BoxBool_proj_0
                               (FStar.FiniteSet.Base.list_nonrepeating
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                @x3)))
                             ;; def=FStar.FiniteSet.Base.fst(302,21-302,42); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                             (or
                              label_11
                              ;; def=FStar.FiniteSet.Base.fst(302,21-302,42); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                              (BoxBool_proj_0
                               (FStar.FiniteSet.Base.list_nonrepeating
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                             ;; def=FStar.FiniteSet.Base.fst(303,21-303,42); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                             (or
                              label_12
                              ;; def=FStar.FiniteSet.Base.fst(303,21-303,42); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                              (BoxBool_proj_0
                               (FStar.FiniteSet.Base.list_nonrepeating
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 @x2
                                 x_b7e5de572d8603e64ece0cd9fa03750b_3))))
                             ;; def=FStar.FiniteSet.Base.fst(304,21-304,66); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                             (forall ((@x7 Term))
                              (! (implies
                                (HasType @x7 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                ;; def=FStar.FiniteSet.Base.fst(304,32-304,65); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                (or
                                 label_13
                                 ;; def=FStar.FiniteSet.Base.fst(304,32-304,65); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                 (not
                                  ;; def=FStar.FiniteSet.Base.fst(304,33-304,65); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                  (and
                                   ;; def=FStar.FiniteSet.Base.fst(304,34-304,47); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     @x3))
                                   ;; def=FStar.FiniteSet.Base.fst(304,51-304,64); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
                               :qid @query.14))
                             ;; def=FStar.FiniteSet.Base.fst(305,21-305,82); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                             (forall ((@x7 Term))
                              (! (implies
                                (HasType @x7 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                ;; def=FStar.FiniteSet.Base.fst(305,32-305,81); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                (or
                                 label_14
                                 ;; def=FStar.FiniteSet.Base.fst(305,32-305,81); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                 (iff
                                  ;; def=FStar.FiniteSet.Base.fst(305,32-305,45); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                  (BoxBool_proj_0
                                   (FStar.List.Tot.Base.mem
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x7
                                    (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x2
                                     x_b7e5de572d8603e64ece0cd9fa03750b_3)))
                                  ;; def=FStar.FiniteSet.Base.fst(305,51-305,81); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                  (or
                                   ;; def=FStar.FiniteSet.Base.fst(305,51-305,64); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     @x3))
                                   ;; def=FStar.FiniteSet.Base.fst(305,68-305,81); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                   (BoxBool_proj_0
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x7
                                     x_b7e5de572d8603e64ece0cd9fa03750b_2))))))
                               :qid @query.15))
                             ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType @x7 Prims.unit)
                                 ;; def=FStar.FiniteSet.Base.fst(306,18-306,66); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                 (=
                                  (FStar.List.Tot.Base.length
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   (FStar.FiniteSet.Base.remove_from_nonrepeating_list
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x2
                                    x_b7e5de572d8603e64ece0cd9fa03750b_3))
                                  (Prims.op_Addition
                                   (FStar.List.Tot.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x3)
                                   (FStar.List.Tot.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_b7e5de572d8603e64ece0cd9fa03750b_2))))
                                ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                (Valid
                                 ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(309,16-309,65)
                                 (ApplyTT @x1 @x7)))
                               :qid @query.16))))
                           :qid @query.13))))
                       :qid @query.11)))
                    :qid @query.10))))
                :qid @query.9)))
             :qid @query.8)))))
        :qid @query.4)))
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

; QUERY ID: (FStar.FiniteSet.Base.union_of_disjoint_nonrepeating_lists_length_lemma, 1)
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
; s: set a -> Prims.GTot nat
(declare-fun Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 (Term) Term)
; kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@x0 Term))
   (! (HasType (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named kinding_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x2)))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named FStar.FiniteSet.Base_pre_typing_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
; interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x1))
     ;; def=FStar.FiniteSet.Base.fst(67,33-67,38); use=FStar.FiniteSet.Base.fst(67,4-67,38)
     (forall ((@x2 Term))
      (! (implies (HasType @x2 (FStar.FiniteSet.Base.set @x1)) (HasType (ApplyTT @x0 @x2) Prims.nat))
       :pattern ((ApplyTT @x0 @x2))
       :qid FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x1)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
  :named FStar.FiniteSet.Base_interpretation_Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962))
(declare-fun Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 (Term) Term)
; typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(68,2-68,28); use=FStar.FiniteSet.Base.fst(68,2-68,28)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x0)
     (Tm_ghost_arrow_5b784708e7c16eb98bdb398b39732962 @x0))
    :pattern ((Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x0))
    :qid typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
  :named typing_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
; interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(68,2-68,28); use=FStar.FiniteSet.Base.fst(68,2-68,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x1) @x0)
     (FStar.List.Tot.Base.length U_zero @x1 (FStar.FiniteSet.Base.set_as_list @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x1) @x0))
    :qid interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
  :named interpretation_Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.FiniteSet.Base.cardinality@tok))
  :named @kick_partial_app_583621cd1cf3ee83dc07a560ed54e3d3))
; Encoding query formula : forall (a: Prims.eqtype) (s1: FStar.FiniteSet.Base.set a) (s2: FStar.FiniteSet.Base.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.FiniteSet.Base.disjoint s1 s2 /\
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.union s1 s2) =
;         FStar.FiniteSet.Base.cardinality s1 + FStar.FiniteSet.Base.cardinality s2 ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (fun s ->
;             FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list s) <: Prims.GTot Prims.nat) ==
;         FStar.FiniteSet.Base.cardinality ==>
;         (forall (any_result: Prims.list a).
;             FStar.FiniteSet.Base.set_as_list s1 == any_result ==>
;             (forall (any_result: Prims.list a).
;                 FStar.FiniteSet.Base.set_as_list s2 == any_result ==>
;                 (forall (any_result: Prims.list a).
;                     FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.union s1 s2) ==
;                     any_result ==>
;                     FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.set_as_list s1) /\
;                     FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.set_as_list s2) /\
;                     FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.union
;                               s1
;                               s2)) /\
;                     (forall (x: a).
;                         ~(FStar.List.Tot.Base.mem x (FStar.FiniteSet.Base.set_as_list s1) /\
;                           FStar.List.Tot.Base.mem x (FStar.FiniteSet.Base.set_as_list s2))) /\
;                     (forall (x: a).
;                         FStar.List.Tot.Base.mem x
;                           (FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.union s1 s2)) <==>
;                         FStar.List.Tot.Base.mem x (FStar.FiniteSet.Base.set_as_list s1) \/
;                         FStar.List.Tot.Base.mem x (FStar.FiniteSet.Base.set_as_list s2)) /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list (FStar.FiniteSet.Base.union
;                                   s1
;                                   s2)) =
;                         FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list s1) +
;                         FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list s2) ==>
;                         p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union_of_disjoint_sets_cardinality_lemma’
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
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.FiniteSet.Base.fst(312,18-312,32); use=FStar.FiniteSet.Base.fst(314,2-315,113)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(312,18-312,32); use=FStar.FiniteSet.Base.fst(314,2-315,113)
           (FStar.FiniteSet.Base.disjoint @x0 @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(314,2-315,113)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(313,18-313,77); use=FStar.FiniteSet.Base.fst(314,2-315,113)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(313,18-313,77); use=FStar.FiniteSet.Base.fst(314,2-315,113)
               (=
                (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2))
                (Prims.op_Addition
                 (FStar.FiniteSet.Base.cardinality @x0 @x1)
                 (FStar.FiniteSet.Base.cardinality @x0 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(314,2-315,113)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(314,2-315,113)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(314,2-315,113)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(314,2-315,113)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(314,2-314,15)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.FiniteSet.Base.fst(314,2-314,15)
             (=
              (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x0)
              (ApplyTT FStar.FiniteSet.Base.cardinality@tok @x0)))
            ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(314,2-315,113)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 (Prims.list U_zero @x0))
                ;; def=FStar.FiniteSet.Base.fst(300,72-315,68); use=FStar.FiniteSet.Base.fst(314,2-315,113)
                (= (FStar.FiniteSet.Base.set_as_list @x0 @x1) @x5))
               ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(314,2-315,113)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 (Prims.list U_zero @x0))
                   ;; def=FStar.FiniteSet.Base.fst(300,86-315,85); use=FStar.FiniteSet.Base.fst(314,2-315,113)
                   (= (FStar.FiniteSet.Base.set_as_list @x0 @x2) @x6))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(314,2-315,113)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (Prims.list U_zero @x0))
                      ;; def=FStar.FiniteSet.Base.fst(300,100-315,113); use=FStar.FiniteSet.Base.fst(314,2-315,113)
                      (=
                       (FStar.FiniteSet.Base.set_as_list
                        @x0
                        (FStar.FiniteSet.Base.union @x0 @x1 @x2))
                       @x7))
                     ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                     (and
                      ;; def=FStar.FiniteSet.Base.fst(301,20-301,41); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                      (or
                       label_3
                       ;; def=FStar.FiniteSet.Base.fst(301,20-301,41); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                       (BoxBool_proj_0
                        (FStar.FiniteSet.Base.list_nonrepeating
                         @x0
                         (FStar.FiniteSet.Base.set_as_list @x0 @x1))))
                      ;; def=FStar.FiniteSet.Base.fst(302,21-302,42); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                      (or
                       label_4
                       ;; def=FStar.FiniteSet.Base.fst(302,21-302,42); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                       (BoxBool_proj_0
                        (FStar.FiniteSet.Base.list_nonrepeating
                         @x0
                         (FStar.FiniteSet.Base.set_as_list @x0 @x2))))
                      ;; def=FStar.FiniteSet.Base.fst(303,21-303,42); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                      (or
                       label_5
                       ;; def=FStar.FiniteSet.Base.fst(303,21-303,42); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                       (BoxBool_proj_0
                        (FStar.FiniteSet.Base.list_nonrepeating
                         @x0
                         (FStar.FiniteSet.Base.set_as_list
                          @x0
                          (FStar.FiniteSet.Base.union @x0 @x1 @x2)))))
                      ;; def=FStar.FiniteSet.Base.fst(304,21-304,66); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                      (forall ((@x8 Term))
                       (! (implies
                         (HasType @x8 @x0)
                         ;; def=FStar.FiniteSet.Base.fst(304,32-304,65); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                         (or
                          label_6
                          ;; def=FStar.FiniteSet.Base.fst(304,32-304,65); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                          (not
                           ;; def=FStar.FiniteSet.Base.fst(304,33-304,65); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                           (and
                            ;; def=FStar.FiniteSet.Base.fst(304,34-304,47); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                            (BoxBool_proj_0
                             (FStar.List.Tot.Base.mem
                              @x0
                              @x8
                              (FStar.FiniteSet.Base.set_as_list @x0 @x1)))
                            ;; def=FStar.FiniteSet.Base.fst(304,51-304,64); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                            (BoxBool_proj_0
                             (FStar.List.Tot.Base.mem
                              @x0
                              @x8
                              (FStar.FiniteSet.Base.set_as_list @x0 @x2)))))))
                        :qid @query.7))
                      ;; def=FStar.FiniteSet.Base.fst(305,21-305,82); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                      (forall ((@x8 Term))
                       (! (implies
                         (HasType @x8 @x0)
                         ;; def=FStar.FiniteSet.Base.fst(305,32-305,81); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                         (or
                          label_7
                          ;; def=FStar.FiniteSet.Base.fst(305,32-305,81); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                          (iff
                           ;; def=FStar.FiniteSet.Base.fst(305,32-305,45); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                           (BoxBool_proj_0
                            (FStar.List.Tot.Base.mem
                             @x0
                             @x8
                             (FStar.FiniteSet.Base.set_as_list
                              @x0
                              (FStar.FiniteSet.Base.union @x0 @x1 @x2))))
                           ;; def=FStar.FiniteSet.Base.fst(305,51-305,81); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                           (or
                            ;; def=FStar.FiniteSet.Base.fst(305,51-305,64); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                            (BoxBool_proj_0
                             (FStar.List.Tot.Base.mem
                              @x0
                              @x8
                              (FStar.FiniteSet.Base.set_as_list @x0 @x1)))
                            ;; def=FStar.FiniteSet.Base.fst(305,68-305,81); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                            (BoxBool_proj_0
                             (FStar.List.Tot.Base.mem
                              @x0
                              @x8
                              (FStar.FiniteSet.Base.set_as_list @x0 @x2)))))))
                        :qid @query.8))
                      ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 Prims.unit)
                          ;; def=FStar.FiniteSet.Base.fst(306,18-306,66); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                          (=
                           (FStar.List.Tot.Base.length
                            U_zero
                            @x0
                            (FStar.FiniteSet.Base.set_as_list
                             @x0
                             (FStar.FiniteSet.Base.union @x0 @x1 @x2)))
                           (Prims.op_Addition
                            (FStar.List.Tot.Base.length
                             U_zero
                             @x0
                             (FStar.FiniteSet.Base.set_as_list @x0 @x1))
                            (FStar.List.Tot.Base.length
                             U_zero
                             @x0
                             (FStar.FiniteSet.Base.set_as_list @x0 @x2)))))
                         ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(315,2-315,51)
                          (ApplyTT @x3 @x8)))
                        :qid @query.9))))
                    :qid @query.6)))
                 :qid @query.5)))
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

; QUERY ID: (FStar.FiniteSet.Base.union_of_disjoint_sets_cardinality_lemma, 1)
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
; Encoding query formula : forall (a: Prims.eqtype)
;   (s1: FStar.FiniteSet.Base.set a)
;   (s2: FStar.FiniteSet.Base.set a)
;   (s3: FStar.FiniteSet.Base.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.FiniteSet.Base.disjoint s1 s2 /\ FStar.FiniteSet.Base.disjoint s2 s3 /\
;     FStar.FiniteSet.Base.disjoint s1 s3 /\
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.union (FStar.FiniteSet.Base.union s1
;                   s2)
;               s3) =
;         FStar.FiniteSet.Base.cardinality s1 + FStar.FiniteSet.Base.cardinality s2 +
;         FStar.FiniteSet.Base.cardinality s3 ==>
;         p pure_result) ==>
;     FStar.FiniteSet.Base.disjoint s1 s2 /\
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.union s1 s2) =
;         FStar.FiniteSet.Base.cardinality s1 + FStar.FiniteSet.Base.cardinality s2 ==>
;         FStar.FiniteSet.Base.disjoint (FStar.FiniteSet.Base.union s1 s2) s3 /\
;         (forall (pure_result: Prims.unit).
;             FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.union (FStar.FiniteSet.Base.union
;                       s1
;                       s2)
;                   s3) =
;             FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.union s1 s2) +
;             FStar.FiniteSet.Base.cardinality s3 ==>
;             p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union_of_three_disjoint_sets_cardinality_lemma’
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
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       (HasType @x3 (FStar.FiniteSet.Base.set @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.FiniteSet.Base.fst(318,18-318,32); use=FStar.FiniteSet.Base.fst(320,2-321,59)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(318,18-318,32); use=FStar.FiniteSet.Base.fst(320,2-321,59)
           (FStar.FiniteSet.Base.disjoint @x0 @x1 @x2))
          ;; def=FStar.FiniteSet.Base.fst(318,36-318,50); use=FStar.FiniteSet.Base.fst(320,2-321,59)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(318,36-318,50); use=FStar.FiniteSet.Base.fst(320,2-321,59)
           (FStar.FiniteSet.Base.disjoint @x0 @x2 @x3))
          ;; def=FStar.FiniteSet.Base.fst(318,54-318,68); use=FStar.FiniteSet.Base.fst(320,2-321,59)
          (Valid
           ;; def=FStar.FiniteSet.Base.fst(318,54-318,68); use=FStar.FiniteSet.Base.fst(320,2-321,59)
           (FStar.FiniteSet.Base.disjoint @x0 @x1 @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(320,2-321,59)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(319,18-319,105); use=FStar.FiniteSet.Base.fst(320,2-321,59)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(319,18-319,105); use=FStar.FiniteSet.Base.fst(320,2-321,59)
               (=
                (FStar.FiniteSet.Base.cardinality
                 @x0
                 (FStar.FiniteSet.Base.union @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2) @x3))
                (Prims.op_Addition
                 (Prims.op_Addition
                  (FStar.FiniteSet.Base.cardinality @x0 @x1)
                  (FStar.FiniteSet.Base.cardinality @x0 @x2))
                 (FStar.FiniteSet.Base.cardinality @x0 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(320,2-321,59)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(320,2-321,59)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(320,2-321,59)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(320,2-321,59)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(320,2-320,42)
         (and
          ;; def=FStar.FiniteSet.Base.fst(312,18-312,32); use=FStar.FiniteSet.Base.fst(320,2-320,42)
          (or
           label_3
           ;; def=FStar.FiniteSet.Base.fst(312,18-312,32); use=FStar.FiniteSet.Base.fst(320,2-320,42)
           (Valid
            ;; def=FStar.FiniteSet.Base.fst(312,18-312,32); use=FStar.FiniteSet.Base.fst(320,2-320,42)
            (FStar.FiniteSet.Base.disjoint @x0 @x1 @x2)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(320,2-320,42)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=FStar.FiniteSet.Base.fst(313,18-313,77); use=FStar.FiniteSet.Base.fst(320,2-320,42)
              (=
               (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2))
               (Prims.op_Addition
                (FStar.FiniteSet.Base.cardinality @x0 @x1)
                (FStar.FiniteSet.Base.cardinality @x0 @x2))))
             ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(321,2-321,42)
             (and
              ;; def=FStar.FiniteSet.Base.fst(312,18-312,32); use=FStar.FiniteSet.Base.fst(321,2-321,42)
              (or
               label_4
               ;; def=FStar.FiniteSet.Base.fst(312,18-312,32); use=FStar.FiniteSet.Base.fst(321,2-321,42)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(312,18-312,32); use=FStar.FiniteSet.Base.fst(321,2-321,42)
                (FStar.FiniteSet.Base.disjoint @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2) @x3)))
              ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(321,2-321,42)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.unit)
                  ;; def=FStar.FiniteSet.Base.fst(313,18-313,77); use=FStar.FiniteSet.Base.fst(321,2-321,42)
                  (=
                   (FStar.FiniteSet.Base.cardinality
                    @x0
                    (FStar.FiniteSet.Base.union @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2) @x3))
                   (Prims.op_Addition
                    (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2))
                    (FStar.FiniteSet.Base.cardinality @x0 @x3))))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(321,2-321,42)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(321,2-321,42)
                  (ApplyTT @x4 @x6)))
                :qid @query.4))))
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

; QUERY ID: (FStar.FiniteSet.Base.union_of_three_disjoint_sets_cardinality_lemma, 1)
; STATUS: unsat
