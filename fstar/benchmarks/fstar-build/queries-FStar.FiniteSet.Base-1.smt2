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
(declare-fun FStar.FiniteSet.Base.list_nonrepeating (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.FiniteSet.Base.mem (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.remove_repeats (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.remove_repeats.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.FiniteSet.Base.set (Term) Term)
(declare-fun FStar.FunctionalExtensionality.feq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.is_restricted (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.restricted_t (Universe Universe Term Term) Term)
(declare-fun FStar.IndefiniteDescription.indefinite_description_ghost (Universe Term Term) Term)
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
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.prop () Term)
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
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_6f7ed314c16302398e68803a14017f08 (Universe Term) Term)
(declare-fun Tm_refine_93385fd564e93508d7fc4407b96209d3 (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a (Term Term) Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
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
; Equation for FStar.FiniteSet.Base.mem
;;; Fact-ids: Name FStar.FiniteSet.Base.mem; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(50,4-50,7); use=FStar.FiniteSet.Base.fst(50,4-50,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.FiniteSet.Base.mem @x0 @x1 @x2) (ApplyTT @x2 @x1))
    :pattern ((FStar.FiniteSet.Base.mem @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.mem))
  :named equation_FStar.FiniteSet.Base.mem))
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
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_repeats; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(58,2-58,82)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
  :named refinement_kinding_Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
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
; _: list a -> prop
(declare-fun Tm_arrow_fee5f54c940342a0686fd52c28a13b14 (Term) Term)
; kinding_Tm_arrow_fee5f54c940342a0686fd52c28a13b14
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,75-64,83); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_fee5f54c940342a0686fd52c28a13b14))
  :named kinding_Tm_arrow_fee5f54c940342a0686fd52c28a13b14))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,75-64,83); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x2)))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_fee5f54c940342a0686fd52c28a13b14))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_fee5f54c940342a0686fd52c28a13b14))
; interpretation_Tm_arrow_fee5f54c940342a0686fd52c28a13b14
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,75-64,83); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x1))
     (and
      ;; def=FStar.FiniteSet.Base.fst(64,75-64,83); use=FStar.FiniteSet.Base.fst(64,2-64,129)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Prims.list U_zero @x1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_fee5f54c940342a0686fd52c28a13b14.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x1)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_fee5f54c940342a0686fd52c28a13b14))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_fee5f54c940342a0686fd52c28a13b14))
(declare-fun Tm_refine_f33150a632086a536100193222fc729e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,43-29,77); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f33150a632086a536100193222fc729e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f33150a632086a536100193222fc729e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f33150a632086a536100193222fc729e))
  :named refinement_kinding_Tm_refine_f33150a632086a536100193222fc729e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,43-29,77); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f33150a632086a536100193222fc729e @x2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x2))
      ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=FStar.FiniteSet.Base.fst(64,2-64,129)
      (exists ((@x3 Term))
       (! (and
         (HasType @x3 (Prims.list U_zero @x2))
         ;; def=FStar.IndefiniteDescription.fsti(29,71-29,74); use=FStar.FiniteSet.Base.fst(64,2-64,129)
         (Valid
          ;; def=FStar.IndefiniteDescription.fsti(29,71-29,74); use=FStar.FiniteSet.Base.fst(64,2-64,129)
          (ApplyTT @x1 @x3)))
        :qid refinement_interpretation_Tm_refine_f33150a632086a536100193222fc729e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f33150a632086a536100193222fc729e @x2)))
    :qid refinement_interpretation_Tm_refine_f33150a632086a536100193222fc729e))
  :named refinement_interpretation_Tm_refine_f33150a632086a536100193222fc729e))
; haseq for Tm_refine_f33150a632086a536100193222fc729e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,43-29,77); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f33150a632086a536100193222fc729e @x0)))
     (Valid (Prims.hasEq U_zero (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f33150a632086a536100193222fc729e @x0))))
    :qid haseqTm_refine_f33150a632086a536100193222fc729e))
  :named haseqTm_refine_f33150a632086a536100193222fc729e))
(declare-fun Tm_refine_b79a2f1f07437f06000050096f22a042 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b79a2f1f07437f06000050096f22a042 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b79a2f1f07437f06000050096f22a042 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b79a2f1f07437f06000050096f22a042))
  :named refinement_kinding_Tm_refine_b79a2f1f07437f06000050096f22a042))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b79a2f1f07437f06000050096f22a042 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,2-64,129)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x2)
         ;; def=FStar.FiniteSet.Base.fst(64,105-64,127); use=FStar.FiniteSet.Base.fst(64,2-64,129)
         (= (FStar.List.Tot.Base.mem @x2 @x4 @x1) (FStar.FiniteSet.Base.mem @x2 @x4 @x3)))
        :qid refinement_interpretation_Tm_refine_b79a2f1f07437f06000050096f22a042.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b79a2f1f07437f06000050096f22a042 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b79a2f1f07437f06000050096f22a042))
  :named refinement_interpretation_Tm_refine_b79a2f1f07437f06000050096f22a042))
; haseq for Tm_refine_b79a2f1f07437f06000050096f22a042
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b79a2f1f07437f06000050096f22a042 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b79a2f1f07437f06000050096f22a042 @x0 @x1))))
    :qid haseqTm_refine_b79a2f1f07437f06000050096f22a042))
  :named haseqTm_refine_b79a2f1f07437f06000050096f22a042))


(declare-fun Tm_abs_180cc1886254ce28eafaf86af905fd12 (Term Term Term) Term)
; typing_Tm_abs_180cc1886254ce28eafaf86af905fd12
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_180cc1886254ce28eafaf86af905fd12 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_180cc1886254ce28eafaf86af905fd12 @x0 @x1 @x2))
    :qid typing_Tm_abs_180cc1886254ce28eafaf86af905fd12))
  :named typing_Tm_abs_180cc1886254ce28eafaf86af905fd12))
; interpretation_Tm_abs_180cc1886254ce28eafaf86af905fd12
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,2-64,129)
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_180cc1886254ce28eafaf86af905fd12 @x0 @x1 @x2)))
     ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,2-64,129)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x0)
        ;; def=FStar.FiniteSet.Base.fst(64,105-64,127); use=FStar.FiniteSet.Base.fst(64,2-64,129)
        (= (FStar.List.Tot.Base.mem @x0 @x3 @x1) (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))
       :qid l_quant_interp_0876f509688a4198d293aad46f2704f3.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_180cc1886254ce28eafaf86af905fd12 @x0 @x1 @x2))))
    :qid l_quant_interp_0876f509688a4198d293aad46f2704f3))
  :named l_quant_interp_0876f509688a4198d293aad46f2704f3))

(declare-fun Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed (Term Term) Term)
; typing_Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1)
     (Tm_arrow_fee5f54c940342a0686fd52c28a13b14 @x0))
    :pattern ((Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1))
    :qid typing_Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed))
  :named typing_Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed))
; interpretation_Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_180cc1886254ce28eafaf86af905fd12 @x1 @x0 @x2)))
    :pattern ((ApplyTT (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x1 @x2) @x0))
    :qid interpretation_Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed))
  :named interpretation_Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed))
(declare-fun Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648))
  :named refinement_kinding_Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fst(58,14-58,34); use=FStar.FiniteSet.Base.fst(64,2-64,129)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.list_nonrepeating @x2 @x1))
      ;; def=FStar.FiniteSet.Base.fst(58,38-58,80); use=FStar.FiniteSet.Base.fst(64,2-64,129)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x2)
         ;; def=FStar.FiniteSet.Base.fst(58,49-58,79); use=FStar.FiniteSet.Base.fst(64,2-64,129)
         (iff
          ;; def=FStar.FiniteSet.Base.fst(58,49-58,61); use=FStar.FiniteSet.Base.fst(64,2-64,129)
          (BoxBool_proj_0 (FStar.List.Tot.Base.mem @x2 @x4 @x1))
          ;; def=FStar.FiniteSet.Base.fst(58,67-58,79); use=FStar.FiniteSet.Base.fst(64,2-64,129)
          (BoxBool_proj_0
           (FStar.List.Tot.Base.mem
            @x2
            @x4
            (FStar.IndefiniteDescription.indefinite_description_ghost
             U_zero
             (Prims.list U_zero @x2)
             (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x2 @x3))))))
        :qid refinement_interpretation_Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648))
  :named refinement_interpretation_Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648))
; haseq for Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(58,2-58,82); use=FStar.FiniteSet.Base.fst(64,2-64,129)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648 @x0 @x1))))
    :qid haseqTm_refine_16f2c98fca4dc20e6ba2dd5ef5473648))
  :named haseqTm_refine_16f2c98fca4dc20e6ba2dd5ef5473648))


















































; Encoding query formula : forall (a: Prims.eqtype) (s: FStar.FiniteSet.Base.set a).
;   (* - Could not prove post-condition *)
;   (exists (x: Prims.list a).
;       forall (x: a). FStar.List.Tot.Base.mem x x = FStar.FiniteSet.Base.mem x s) /\
;   (forall (any_result: p: (_: Prims.list a -> Prims.prop){exists (x: Prims.list a). p x}).
;       (fun xs -> forall (x: a). FStar.List.Tot.Base.mem x xs = FStar.FiniteSet.Base.mem x s) ==
;       any_result ==>
;       (forall (any_result:
;           x:
;           Prims.list a {forall (x: a). FStar.List.Tot.Base.mem x x = FStar.FiniteSet.Base.mem x s}).
;           FStar.IndefiniteDescription.indefinite_description_ghost (Prims.list a)
;             (fun xs -> forall (x: a). FStar.List.Tot.Base.mem x xs = FStar.FiniteSet.Base.mem x s) ==
;           any_result ==>
;           (forall (return_val:
;               x:
;               Prims.list a
;                 {forall (x: a). FStar.List.Tot.Base.mem x x = FStar.FiniteSet.Base.mem x s}).
;               return_val ==
;               FStar.IndefiniteDescription.indefinite_description_ghost (Prims.list a)
;                 (fun xs ->
;                     forall (x: a). FStar.List.Tot.Base.mem x xs = FStar.FiniteSet.Base.mem x s) ==>
;               FStar.IndefiniteDescription.indefinite_description_ghost (Prims.list a)
;                 (fun xs ->
;                     forall (x: a). FStar.List.Tot.Base.mem x xs = FStar.FiniteSet.Base.mem x s) ==
;               return_val ==>
;               (forall (any_result:
;                   ys:
;                   Prims.list a
;                     { FStar.FiniteSet.Base.list_nonrepeating ys /\
;                       (forall (y: a).
;                           FStar.List.Tot.Base.mem y ys <==>
;                           FStar.List.Tot.Base.mem y
;                             (FStar.IndefiniteDescription.indefinite_description_ghost (Prims.list a)
;                                 (fun xs ->
;                                     forall (x: a).
;                                       FStar.List.Tot.Base.mem x xs = FStar.FiniteSet.Base.mem x s)))
;                     }).
;                   FStar.FiniteSet.Base.remove_repeats (FStar.IndefiniteDescription.indefinite_description_ghost
;                         (Prims.list a)
;                         (fun xs ->
;                             forall (x: a).
;                               FStar.List.Tot.Base.mem x xs = FStar.FiniteSet.Base.mem x s)) ==
;                   any_result ==>
;                   FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.remove_repeats (FStar.IndefiniteDescription.indefinite_description_ghost
;                             (Prims.list a)
;                             (fun xs ->
;                                 forall (x: a).
;                                   FStar.List.Tot.Base.mem x xs = FStar.FiniteSet.Base.mem x s))) /\
;                   (forall (y: a).
;                       FStar.List.Tot.Base.mem y
;                         (FStar.FiniteSet.Base.remove_repeats (FStar.IndefiniteDescription.indefinite_description_ghost
;                                 (Prims.list a)
;                                 (fun xs ->
;                                     forall (x: a).
;                                       FStar.List.Tot.Base.mem x xs = FStar.FiniteSet.Base.mem x s))) <==>
;                       FStar.List.Tot.Base.mem y
;                         (FStar.IndefiniteDescription.indefinite_description_ghost (Prims.list a)
;                             (fun xs ->
;                                 forall (x: a).
;                                   FStar.List.Tot.Base.mem x xs = FStar.FiniteSet.Base.mem x s))) ==>
;                   FStar.FiniteSet.Base.list_nonrepeating (FStar.FiniteSet.Base.remove_repeats (FStar.IndefiniteDescription.indefinite_description_ghost
;                             (Prims.list a)
;                             (fun xs ->
;                                 forall (x: a).
;                                   FStar.List.Tot.Base.mem x xs = FStar.FiniteSet.Base.mem x s))) /\
;                   (forall (x: a).
;                       FStar.List.Tot.Base.mem x
;                         (FStar.FiniteSet.Base.remove_repeats (FStar.IndefiniteDescription.indefinite_description_ghost
;                                 (Prims.list a)
;                                 (fun xs ->
;                                     forall (x: a).
;                                       FStar.List.Tot.Base.mem x xs = FStar.FiniteSet.Base.mem x s))) =
;                       FStar.FiniteSet.Base.mem x s)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let set_as_list’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.FiniteSet.Base.set @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(64,2-64,129)
      (and
       ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=FStar.FiniteSet.Base.fst(64,95-64,127)
       (or
        label_1
        ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=FStar.FiniteSet.Base.fst(64,95-64,127)
        (exists ((@x2 Term))
         (! (and
           (HasType @x2 (Prims.list U_zero @x0))
           ;; def=FStar.FiniteSet.Base.fst(64,95-64,127); use=FStar.FiniteSet.Base.fst(64,95-64,127)
           (forall ((@x3 Term))
            (! (implies
              (HasType @x3 @x0)
              ;; def=FStar.FiniteSet.Base.fst(64,105-64,127); use=FStar.FiniteSet.Base.fst(64,105-64,127)
              (= (FStar.List.Tot.Base.mem @x0 @x3 @x2) (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
             :qid @query.2)))
          :qid @query.1)))
       ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(64,2-64,129)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_refine_f33150a632086a536100193222fc729e @x0))
           ;; def=FStar.IndefiniteDescription.fsti(29,44-29,45); use=FStar.FiniteSet.Base.fst(64,2-64,129)
           (= (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1) @x2))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(64,2-64,129)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Tm_refine_b79a2f1f07437f06000050096f22a042 @x0 @x1))
              ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=FStar.FiniteSet.Base.fst(64,17-64,129)
              (=
               (FStar.IndefiniteDescription.indefinite_description_ghost
                U_zero
                (Prims.list U_zero @x0)
                (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1))
               @x3))
             ;; def=Prims.fst(322,2-322,58); use=FStar.FiniteSet.Base.fst(64,2-64,129)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (Tm_refine_b79a2f1f07437f06000050096f22a042 @x0 @x1))
                 ;; def=Prims.fst(322,26-322,41); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                 (=
                  @x4
                  (FStar.IndefiniteDescription.indefinite_description_ghost
                   U_zero
                   (Prims.list U_zero @x0)
                   (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1)))
                 ;; def=FStar.FiniteSet.Base.fst(57,37-64,129); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                 (=
                  (FStar.IndefiniteDescription.indefinite_description_ghost
                   U_zero
                   (Prims.list U_zero @x0)
                   (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1))
                  @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (Tm_refine_16f2c98fca4dc20e6ba2dd5ef5473648 @x0 @x1))
                    ;; def=FStar.FiniteSet.Base.fst(63,46-64,129); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                    (=
                     (FStar.FiniteSet.Base.remove_repeats
                      @x0
                      (FStar.IndefiniteDescription.indefinite_description_ghost
                       U_zero
                       (Prims.list U_zero @x0)
                       (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1)))
                     @x5)
                    ;; def=FStar.FiniteSet.Base.fst(58,14-58,34); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                    (BoxBool_proj_0
                     (FStar.FiniteSet.Base.list_nonrepeating
                      @x0
                      (FStar.FiniteSet.Base.remove_repeats
                       @x0
                       (FStar.IndefiniteDescription.indefinite_description_ghost
                        U_zero
                        (Prims.list U_zero @x0)
                        (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1)))))
                    ;; def=FStar.FiniteSet.Base.fst(58,38-58,80); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                    (forall ((@x6 Term))
                     (! (implies
                       (HasType @x6 @x0)
                       ;; def=FStar.FiniteSet.Base.fst(58,49-58,79); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                       (iff
                        ;; def=FStar.FiniteSet.Base.fst(58,49-58,61); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                        (BoxBool_proj_0
                         (FStar.List.Tot.Base.mem
                          @x0
                          @x6
                          (FStar.FiniteSet.Base.remove_repeats
                           @x0
                           (FStar.IndefiniteDescription.indefinite_description_ghost
                            U_zero
                            (Prims.list U_zero @x0)
                            (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1)))))
                        ;; def=FStar.FiniteSet.Base.fst(58,67-58,79); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                        (BoxBool_proj_0
                         (FStar.List.Tot.Base.mem
                          @x0
                          @x6
                          (FStar.IndefiniteDescription.indefinite_description_ghost
                           U_zero
                           (Prims.list U_zero @x0)
                           (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1))))))
                      :qid @query.7)))
                   ;; def=FStar.FiniteSet.Base.fst(63,58-63,116); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                   (and
                    ;; def=FStar.FiniteSet.Base.fst(63,58-63,78); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                    (or
                     label_2
                     ;; def=FStar.FiniteSet.Base.fst(63,58-63,78); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                     (BoxBool_proj_0
                      (FStar.FiniteSet.Base.list_nonrepeating
                       @x0
                       (FStar.FiniteSet.Base.remove_repeats
                        @x0
                        (FStar.IndefiniteDescription.indefinite_description_ghost
                         U_zero
                         (Prims.list U_zero @x0)
                         (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1))))))
                    ;; def=FStar.FiniteSet.Base.fst(63,82-63,116); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                    (forall ((@x6 Term))
                     (! (implies
                       (HasType @x6 @x0)
                       ;; def=FStar.FiniteSet.Base.fst(63,93-63,115); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                       (or
                        label_3
                        ;; def=FStar.FiniteSet.Base.fst(63,93-63,115); use=FStar.FiniteSet.Base.fst(64,2-64,129)
                        (=
                         (FStar.List.Tot.Base.mem
                          @x0
                          @x6
                          (FStar.FiniteSet.Base.remove_repeats
                           @x0
                           (FStar.IndefiniteDescription.indefinite_description_ghost
                            U_zero
                            (Prims.list U_zero @x0)
                            (Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed @x0 @x1))))
                         (FStar.FiniteSet.Base.mem @x0 @x6 @x1))))
                      :qid @query.8))))
                  :qid @query.6)))
               :qid @query.5)))
            :qid @query.4)))
         :qid @query.3))))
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

; QUERY ID: (FStar.FiniteSet.Base.set_as_list, 1)
; STATUS: unsat
