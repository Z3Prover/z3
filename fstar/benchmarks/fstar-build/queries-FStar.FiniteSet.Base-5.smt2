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

(declare-fun FStar.FiniteSet.Base.cardinality (Term Term) Term)
(declare-fun FStar.FiniteSet.Base.difference (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.difference_lists (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.difference_lists.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.disjoint (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.has_elements (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.intersect_lists (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.intersect_lists.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.intersection (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.intro_set (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.list_nonrepeating (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.FiniteSet.Base.mem (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.remove_repeats (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.remove_repeats.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.FiniteSet.Base.set (Term) Term)
(declare-fun FStar.FiniteSet.Base.set_as_list (Term Term) Term)
(declare-fun FStar.FiniteSet.Base.union (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.union_lists (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.union_lists.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.feq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.is_restricted (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.restricted_t (Universe Universe Term Term) Term)
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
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
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_180cc1886254ce28eafaf86af905fd12 (Term Term Term) Term)
(declare-fun Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 (Term) Term)
(declare-fun Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe (Term Term Term) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_cba5802f7f515da5b03a10290687995d (Term Term Term) Term)
(declare-fun Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed (Term Term) Term)
(declare-fun Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19 (Term Term Term) Term)
(declare-fun Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad (Term Term Term) Term)
(declare-fun Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd (Term Term Term) Term)
; _: a -> Type0
(declare-fun Tm_arrow_0553650af713612dba0a4f43354e9231 (Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: a -> Prims.prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; _: a -> Prims.bool
(declare-fun Tm_arrow_84543425b818e2d10a976186b8e8c250 (Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; xs: list a -> prop
(declare-fun Tm_arrow_fee5f54c940342a0686fd52c28a13b14 (Term) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 (Term Term) Term)
(declare-fun Tm_refine_4f66bcd1a830e3bf9add569516731d3d (Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_6f7ed314c16302398e68803a14017f08 (Universe Term) Term)
(declare-fun Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0 (Term) Term)
(declare-fun Tm_refine_891dcd33b24a868e30cc4313b9584bd3 (Term Term Term) Term)
(declare-fun Tm_refine_93385fd564e93508d7fc4407b96209d3 (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a (Term Term) Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 (Term Term Term) Term)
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
; Equation for FStar.FiniteSet.Base.intro_set
;;; Fact-ids: Name FStar.FiniteSet.Base.intro_set; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(70,4-70,13); use=FStar.FiniteSet.Base.fst(70,4-70,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.FiniteSet.Base.intro_set @x0 @x1 @x2) @x1)
    :pattern ((FStar.FiniteSet.Base.intro_set @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.intro_set))
  :named equation_FStar.FiniteSet.Base.intro_set))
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
; interpretation_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6
;;; Fact-ids: Name FStar.FiniteSet.Base.has_elements; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=FStar.FiniteSet.Base.fst(42,36-42,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x1) @x0) Prims.bool)
    :pattern ((ApplyTT (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x1) @x0))
    :qid interpretation_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
  :named interpretation_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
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
; kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: Name FStar.List.Tot.Base.list_refb; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.union_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,61-99,131); use=FStar.FiniteSet.Base.fst(99,61-99,131)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4f66bcd1a830e3bf9add569516731d3d))
  :named refinement_kinding_Tm_refine_4f66bcd1a830e3bf9add569516731d3d))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.intro_set; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(71,7-71,14); use=FStar.FiniteSet.Base.fst(71,7-71,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0))
  :named refinement_kinding_Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0))
; refinement kinding
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(125,2-125,75); use=FStar.FiniteSet.Base.fst(125,2-125,75)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_891dcd33b24a868e30cc4313b9584bd3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_891dcd33b24a868e30cc4313b9584bd3))
  :named refinement_kinding_Tm_refine_891dcd33b24a868e30cc4313b9584bd3))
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
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; refinement kinding
;;; Fact-ids: Name FStar.FiniteSet.Base.intersect_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(112,2-112,72); use=FStar.FiniteSet.Base.fst(112,2-112,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
  :named refinement_kinding_Tm_refine_f40dd8ce48c31b7cde2474bbdb0f4957))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (a: Prims.eqtype) (s1: FStar.FiniteSet.Base.set a) (s2: FStar.FiniteSet.Base.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.union s1 s2) +
;         FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.intersection s1 s2) =
;         FStar.FiniteSet.Base.cardinality s1 + FStar.FiniteSet.Base.cardinality s2 ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.cardinality s1 =
;         FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.difference s1 s2) +
;         FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.intersection s1 s2) ==>
;         (forall (pure_result: Prims.unit).
;             FStar.FiniteSet.Base.cardinality s2 =
;             FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.difference s2 s1) +
;             FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.intersection s2 s1) ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.FiniteSet.Base.union s1 s2 ==
;                 FStar.FiniteSet.Base.union (FStar.FiniteSet.Base.union (FStar.FiniteSet.Base.difference
;                           s1
;                           s2)
;                       (FStar.FiniteSet.Base.intersection s1 s2))
;                   (FStar.FiniteSet.Base.difference s2 s1) ==>
;                 FStar.FiniteSet.Base.disjoint (FStar.FiniteSet.Base.difference s1 s2)
;                   (FStar.FiniteSet.Base.intersection s1 s2) /\
;                 FStar.FiniteSet.Base.disjoint (FStar.FiniteSet.Base.intersection s1 s2)
;                   (FStar.FiniteSet.Base.difference s2 s1) /\
;                 FStar.FiniteSet.Base.disjoint (FStar.FiniteSet.Base.difference s1 s2)
;                   (FStar.FiniteSet.Base.difference s2 s1) /\
;                 (forall (pure_result: Prims.unit).
;                     FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.union (FStar.FiniteSet.Base.union
;                               (FStar.FiniteSet.Base.difference s1 s2)
;                               (FStar.FiniteSet.Base.intersection s1 s2))
;                           (FStar.FiniteSet.Base.difference s2 s1)) =
;                     FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.difference s1 s2) +
;                     FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.intersection s1 s2) +
;                     FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.difference s2 s1) ==>
;                     FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.intersection s1 s2)
;                       (FStar.FiniteSet.Base.intersection s2 s1) /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.FunctionalExtensionality.feq (FStar.FiniteSet.Base.intersection s1 s2)
;                           (FStar.FiniteSet.Base.intersection s2 s1) ==>
;                         p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intersection_cardinality_helper’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(339,2-343,56)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(338,8-338,104); use=FStar.FiniteSet.Base.fst(339,2-343,56)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(338,8-338,104); use=FStar.FiniteSet.Base.fst(339,2-343,56)
               (=
                (Prims.op_Addition
                 (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2))
                 (FStar.FiniteSet.Base.cardinality
                  @x0
                  (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
                (Prims.op_Addition
                 (FStar.FiniteSet.Base.cardinality @x0 @x1)
                 (FStar.FiniteSet.Base.cardinality @x0 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(339,2-343,56)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(339,2-343,56)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(339,2-343,56)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(339,2-343,56)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(339,2-339,56)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.FiniteSet.Base.fst(326,17-326,99); use=FStar.FiniteSet.Base.fst(339,2-339,56)
             (=
              (FStar.FiniteSet.Base.cardinality @x0 @x1)
              (Prims.op_Addition
               (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.difference @x0 @x1 @x2))
               (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))))
            ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(340,2-340,56)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 Prims.unit)
                ;; def=FStar.FiniteSet.Base.fst(326,17-326,99); use=FStar.FiniteSet.Base.fst(340,2-340,56)
                (=
                 (FStar.FiniteSet.Base.cardinality @x0 @x2)
                 (Prims.op_Addition
                  (FStar.FiniteSet.Base.cardinality
                   @x0
                   (FStar.FiniteSet.Base.difference @x0 @x2 @x1))
                  (FStar.FiniteSet.Base.cardinality
                   @x0
                   (FStar.FiniteSet.Base.intersection @x0 @x2 @x1)))))
               ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(341,2-341,39)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 Prims.unit)
                   ;; def=FStar.FiniteSet.Base.fst(332,8-332,97); use=FStar.FiniteSet.Base.fst(341,2-341,39)
                   (=
                    (FStar.FiniteSet.Base.union @x0 @x1 @x2)
                    (FStar.FiniteSet.Base.union
                     @x0
                     (FStar.FiniteSet.Base.union
                      @x0
                      (FStar.FiniteSet.Base.difference @x0 @x1 @x2)
                      (FStar.FiniteSet.Base.intersection @x0 @x1 @x2))
                     (FStar.FiniteSet.Base.difference @x0 @x2 @x1))))
                  ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(342,2-342,48)
                  (and
                   ;; def=FStar.FiniteSet.Base.fst(318,18-318,32); use=FStar.FiniteSet.Base.fst(342,2-342,48)
                   (or
                    label_3
                    ;; def=FStar.FiniteSet.Base.fst(318,18-318,32); use=FStar.FiniteSet.Base.fst(342,2-342,48)
                    (Valid
                     ;; def=FStar.FiniteSet.Base.fst(318,18-318,32); use=FStar.FiniteSet.Base.fst(342,2-342,48)
                     (FStar.FiniteSet.Base.disjoint
                      @x0
                      (FStar.FiniteSet.Base.difference @x0 @x1 @x2)
                      (FStar.FiniteSet.Base.intersection @x0 @x1 @x2))))
                   ;; def=FStar.FiniteSet.Base.fst(318,36-318,50); use=FStar.FiniteSet.Base.fst(342,2-342,48)
                   (or
                    label_4
                    ;; def=FStar.FiniteSet.Base.fst(318,36-318,50); use=FStar.FiniteSet.Base.fst(342,2-342,48)
                    (Valid
                     ;; def=FStar.FiniteSet.Base.fst(318,36-318,50); use=FStar.FiniteSet.Base.fst(342,2-342,48)
                     (FStar.FiniteSet.Base.disjoint
                      @x0
                      (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)
                      (FStar.FiniteSet.Base.difference @x0 @x2 @x1))))
                   ;; def=FStar.FiniteSet.Base.fst(318,54-318,68); use=FStar.FiniteSet.Base.fst(342,2-342,48)
                   (or
                    label_5
                    ;; def=FStar.FiniteSet.Base.fst(318,54-318,68); use=FStar.FiniteSet.Base.fst(342,2-342,48)
                    (Valid
                     ;; def=FStar.FiniteSet.Base.fst(318,54-318,68); use=FStar.FiniteSet.Base.fst(342,2-342,48)
                     (FStar.FiniteSet.Base.disjoint
                      @x0
                      (FStar.FiniteSet.Base.difference @x0 @x1 @x2)
                      (FStar.FiniteSet.Base.difference @x0 @x2 @x1))))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(342,2-342,48)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 Prims.unit)
                       ;; def=FStar.FiniteSet.Base.fst(319,18-319,105); use=FStar.FiniteSet.Base.fst(342,2-342,48)
                       (=
                        (FStar.FiniteSet.Base.cardinality
                         @x0
                         (FStar.FiniteSet.Base.union
                          @x0
                          (FStar.FiniteSet.Base.union
                           @x0
                           (FStar.FiniteSet.Base.difference @x0 @x1 @x2)
                           (FStar.FiniteSet.Base.intersection @x0 @x1 @x2))
                          (FStar.FiniteSet.Base.difference @x0 @x2 @x1)))
                        (Prims.op_Addition
                         (Prims.op_Addition
                          (FStar.FiniteSet.Base.cardinality
                           @x0
                           (FStar.FiniteSet.Base.difference @x0 @x1 @x2))
                          (FStar.FiniteSet.Base.cardinality
                           @x0
                           (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
                         (FStar.FiniteSet.Base.cardinality
                          @x0
                          (FStar.FiniteSet.Base.difference @x0 @x2 @x1)))))
                      ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(343,2-343,8)
                      (and
                       ;; def=FStar.FiniteSet.Base.fst(343,9-343,56); use=FStar.FiniteSet.Base.fst(343,2-343,8)
                       (or
                        label_6
                        ;; def=FStar.FiniteSet.Base.fst(343,9-343,56); use=FStar.FiniteSet.Base.fst(343,2-343,8)
                        (Valid
                         ;; def=FStar.FiniteSet.Base.fst(343,9-343,56); use=FStar.FiniteSet.Base.fst(343,2-343,8)
                         (FStar.FunctionalExtensionality.feq
                          U_zero
                          U_zero
                          @x0
                          (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
                          (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)
                          (FStar.FiniteSet.Base.intersection @x0 @x2 @x1))))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(343,2-343,8)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 Prims.unit)
                           ;; def=FStar.FiniteSet.Base.fst(343,9-343,56); use=FStar.FiniteSet.Base.fst(343,2-343,8)
                           (Valid
                            ;; def=FStar.FiniteSet.Base.fst(343,9-343,56); use=FStar.FiniteSet.Base.fst(343,2-343,8)
                            (FStar.FunctionalExtensionality.feq
                             U_zero
                             U_zero
                             @x0
                             (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
                             (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)
                             (FStar.FiniteSet.Base.intersection @x0 @x2 @x1))))
                          ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(343,2-343,8)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(343,2-343,8)
                           (ApplyTT @x3 @x8)))
                         :qid @query.7))))
                     :qid @query.6))))
                 :qid @query.5)))
              :qid @query.4)))
           :qid @query.3)))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 20000000)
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

; QUERY ID: (FStar.FiniteSet.Base.intersection_cardinality_helper, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.intersection_cardinality_fact (Dummy_sort) Term)
(declare-fun Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c () Term)
(declare-fun Tm_abs_2351f3e974c9368997c2f743f0392e92 (Term) Term)
(declare-fun Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4 (Term Term) Term)
; s: set a -> Prims.GTot prop
(declare-fun Tm_arrow_02e66b651ee6f98be8e6f33408e7630d (Term) Term)
; a: eqtype -> Prims.GTot prop
(declare-fun Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f () Term)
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
; Equation for FStar.FiniteSet.Base.intersection_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
     (FStar.FiniteSet.Base.intersection_cardinality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
      (FStar.FiniteSet.Base.intersection_cardinality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.intersection_cardinality_fact))
  :named defn_equation_FStar.FiniteSet.Base.intersection_cardinality_fact))
; Equation for FStar.FiniteSet.Base.intersection_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
      (FStar.FiniteSet.Base.intersection_cardinality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(334,2-335,98); use=FStar.FiniteSet.Base.fsti(334,2-335,98)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(335,4-335,98); use=FStar.FiniteSet.Base.fsti(335,4-335,98)
        (=
         (Prims.op_Addition
          (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x3))
          (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
         (Prims.op_Addition
          (FStar.FiniteSet.Base.cardinality @x1 @x2)
          (FStar.FiniteSet.Base.cardinality @x1 @x3))))
       :pattern
        ((FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.intersection_cardinality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
      (FStar.FiniteSet.Base.intersection_cardinality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.intersection_cardinality_fact))
  :named equation_FStar.FiniteSet.Base.intersection_cardinality_fact))
; interpretation_Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(334,21-335,98); use=FStar.FiniteSet.Base.fsti(334,21-335,98)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_2351f3e974c9368997c2f743f0392e92 @x0)))
    :pattern ((ApplyTT Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c @x0))
    :qid interpretation_Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c))
  :named interpretation_Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c))
; interpretation_Tm_abs_2351f3e974c9368997c2f743f0392e92
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(334,33-335,98); use=FStar.FiniteSet.Base.fsti(334,33-335,98)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_2351f3e974c9368997c2f743f0392e92 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_2351f3e974c9368997c2f743f0392e92 @x1) @x0))
    :qid interpretation_Tm_abs_2351f3e974c9368997c2f743f0392e92))
  :named interpretation_Tm_abs_2351f3e974c9368997c2f743f0392e92))
; interpretation_Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(334,33-335,98); use=FStar.FiniteSet.Base.fsti(334,33-335,98)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4 @x1 @x2) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.int
       (Prims.op_Addition
        (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x0))
        (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x0)))
       (Prims.op_Addition
        (FStar.FiniteSet.Base.cardinality @x1 @x2)
        (FStar.FiniteSet.Base.cardinality @x1 @x0)))))
    :pattern ((ApplyTT (Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4))
  :named interpretation_Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4))
; kinding_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(175,25-175,30); use=FStar.FiniteSet.Base.fsti(175,21-175,31)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d))
  :named kinding_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d))
; kinding_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c))
   ;; def=FStar.FiniteSet.Base.fsti(334,2-335,98); use=FStar.FiniteSet.Base.fsti(334,2-335,98)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(335,4-335,98); use=FStar.FiniteSet.Base.fsti(335,4-335,98)
      (=
       (Prims.op_Addition
        (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2))
        (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
       (Prims.op_Addition
        (FStar.FiniteSet.Base.cardinality @x0 @x1)
        (FStar.FiniteSet.Base.cardinality @x0 @x2))))
     :pattern
      ((FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
     :qid l_quant_interp_2861009bee7ddc7ce9523bd73c077470)))
  :named l_quant_interp_2861009bee7ddc7ce9523bd73c077470))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.intersection_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.intersection_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.intersection_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.intersection_cardinality_fact))
; typing_Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c))
; typing_Tm_abs_2351f3e974c9368997c2f743f0392e92
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(334,33-335,98); use=FStar.FiniteSet.Base.fsti(334,33-335,98)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_2351f3e974c9368997c2f743f0392e92 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_2351f3e974c9368997c2f743f0392e92 @x0))
    :qid typing_Tm_abs_2351f3e974c9368997c2f743f0392e92))
  :named typing_Tm_abs_2351f3e974c9368997c2f743f0392e92))
; typing_Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(334,33-335,98); use=FStar.FiniteSet.Base.fsti(334,33-335,98)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4 @x0 @x1))
    :qid typing_Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4))
  :named typing_Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f50eaf9418d872374eed1da7e8a5cf63 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_f50eaf9418d872374eed1da7e8a5cf63 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f50eaf9418d872374eed1da7e8a5cf63))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(348,2-351,43)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f50eaf9418d872374eed1da7e8a5cf63)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(348,2-351,43)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.eqtype)
         ;; def=FStar.FiniteSet.Base.fst(348,2-351,43); use=FStar.FiniteSet.Base.fst(348,2-351,43)
         (forall ((@x3 Term) (@x4 Term))
          (! (implies
            (and
             (HasType @x3 (FStar.FiniteSet.Base.set @x2))
             (HasType @x4 (FStar.FiniteSet.Base.set @x2)))
            ;; def=FStar.FiniteSet.Base.fst(349,4-349,98); use=FStar.FiniteSet.Base.fst(348,2-351,43)
            (=
             (Prims.op_Addition
              (FStar.FiniteSet.Base.cardinality @x2 (FStar.FiniteSet.Base.union @x2 @x3 @x4))
              (FStar.FiniteSet.Base.cardinality @x2 (FStar.FiniteSet.Base.intersection @x2 @x3 @x4)))
             (Prims.op_Addition
              (FStar.FiniteSet.Base.cardinality @x2 @x3)
              (FStar.FiniteSet.Base.cardinality @x2 @x4))))
           :qid refinement_interpretation_Tm_refine_f50eaf9418d872374eed1da7e8a5cf63.2)))
        :qid refinement_interpretation_Tm_refine_f50eaf9418d872374eed1da7e8a5cf63.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f50eaf9418d872374eed1da7e8a5cf63))
    :qid refinement_interpretation_Tm_refine_f50eaf9418d872374eed1da7e8a5cf63))
  :named refinement_interpretation_Tm_refine_f50eaf9418d872374eed1da7e8a5cf63))
; haseq for Tm_refine_f50eaf9418d872374eed1da7e8a5cf63
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f50eaf9418d872374eed1da7e8a5cf63))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_f50eaf9418d872374eed1da7e8a5cf63))

; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.intersection_cardinality_fact ==> p pure_result) ==>
;     (forall (b:
;         Prims.squash (forall (x: Prims.eqtype)
;               (s1: FStar.FiniteSet.Base.set x)
;               (s2: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.union s1 s2) +
;               FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.intersection s1 s2) =
;               FStar.FiniteSet.Base.cardinality s1 + FStar.FiniteSet.Base.cardinality s2))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype)
;               (s1: FStar.FiniteSet.Base.set x)
;               (s2: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.union s1 s2) +
;               FStar.FiniteSet.Base.cardinality (FStar.FiniteSet.Base.intersection s1 s2) =
;               FStar.FiniteSet.Base.cardinality s1 + FStar.FiniteSet.Base.cardinality s2)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intersection_cardinality_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(348,2-351,43)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(347,8-347,39); use=FStar.FiniteSet.Base.fst(348,2-351,43)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(347,8-347,39); use=FStar.FiniteSet.Base.fst(348,2-351,43)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(347,8-347,39); use=FStar.FiniteSet.Base.fst(348,2-351,43)
                (FStar.FiniteSet.Base.intersection_cardinality_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(348,2-351,43)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(348,2-351,43)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(348,2-351,43)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(348,2-351,43)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.FiniteSet.Base.fst(348,2-351,43)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 Tm_refine_f50eaf9418d872374eed1da7e8a5cf63)
            ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(348,2-351,43)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 Tm_refine_f50eaf9418d872374eed1da7e8a5cf63)
               ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(348,2-351,43)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(348,2-351,43)
                (ApplyTT @x1 @x3)))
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

; QUERY ID: (FStar.FiniteSet.Base.intersection_cardinality_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.difference_contains_fact (Dummy_sort) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Tm_abs_2091cd7b7c77c6718795fcf336fb8285 (Term Term Term) Term)
(declare-fun Tm_abs_614899ea70c63f281968c3ef3775e082 () Term)
(declare-fun Tm_abs_63708d3e9c8c32873decf0d19ed60fa0 (Term) Term)
(declare-fun Tm_abs_bfa363e59321f21d41fe1018f997d2fa (Term Term) Term)
; Equation for FStar.FiniteSet.Base.difference_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
     (FStar.FiniteSet.Base.difference_contains_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_614899ea70c63f281968c3ef3775e082))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
      (FStar.FiniteSet.Base.difference_contains_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.difference_contains_fact))
  :named defn_equation_FStar.FiniteSet.Base.difference_contains_fact))
; Equation for FStar.FiniteSet.Base.difference_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
      (FStar.FiniteSet.Base.difference_contains_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(343,2-344,60); use=FStar.FiniteSet.Base.fsti(343,2-344,60)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         (HasType @x4 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(344,4-344,60); use=FStar.FiniteSet.Base.fsti(344,4-344,60)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(344,4-344,28); use=FStar.FiniteSet.Base.fsti(344,4-344,28)
         (BoxBool_proj_0
          (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.difference @x1 @x2 @x3)))
         ;; def=FStar.FiniteSet.Base.fsti(344,34-344,60); use=FStar.FiniteSet.Base.fsti(344,34-344,60)
         (and
          ;; def=FStar.FiniteSet.Base.fsti(344,34-344,42); use=FStar.FiniteSet.Base.fsti(344,34-344,42)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2))
          (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3))))))
       :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.difference @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.difference_contains_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
      (FStar.FiniteSet.Base.difference_contains_fact @u0))
    :qid equation_FStar.FiniteSet.Base.difference_contains_fact))
  :named equation_FStar.FiniteSet.Base.difference_contains_fact))
; Equation for Prims.l_iff
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.l_iff @x0 @x1) (Prims.l_and (Prims.l_imp @x0 @x1) (Prims.l_imp @x1 @x0)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid equation_Prims.l_iff))
  :named equation_Prims.l_iff))
; interpretation_Tm_abs_2091cd7b7c77c6718795fcf336fb8285
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,45-344,60); use=FStar.FiniteSet.Base.fsti(343,45-344,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2091cd7b7c77c6718795fcf336fb8285 @x1 @x2 @x3) @x0)
     (Prims.l_iff
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.difference @x1 @x2 @x3)))
      (Prims.l_and
       (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
       (Prims.b2t (Prims.op_Negation (FStar.FiniteSet.Base.mem @x1 @x0 @x3))))))
    :pattern ((ApplyTT (Tm_abs_2091cd7b7c77c6718795fcf336fb8285 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_2091cd7b7c77c6718795fcf336fb8285))
  :named interpretation_Tm_abs_2091cd7b7c77c6718795fcf336fb8285))
; interpretation_Tm_abs_614899ea70c63f281968c3ef3775e082
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,21-344,60); use=FStar.FiniteSet.Base.fsti(343,21-344,60)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_614899ea70c63f281968c3ef3775e082 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_63708d3e9c8c32873decf0d19ed60fa0 @x0)))
    :pattern ((ApplyTT Tm_abs_614899ea70c63f281968c3ef3775e082 @x0))
    :qid interpretation_Tm_abs_614899ea70c63f281968c3ef3775e082))
  :named interpretation_Tm_abs_614899ea70c63f281968c3ef3775e082))
; interpretation_Tm_abs_63708d3e9c8c32873decf0d19ed60fa0
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,33-344,60); use=FStar.FiniteSet.Base.fsti(343,33-344,60)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_63708d3e9c8c32873decf0d19ed60fa0 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_bfa363e59321f21d41fe1018f997d2fa @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_63708d3e9c8c32873decf0d19ed60fa0 @x1) @x0))
    :qid interpretation_Tm_abs_63708d3e9c8c32873decf0d19ed60fa0))
  :named interpretation_Tm_abs_63708d3e9c8c32873decf0d19ed60fa0))
; interpretation_Tm_abs_bfa363e59321f21d41fe1018f997d2fa
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,45-344,60); use=FStar.FiniteSet.Base.fsti(343,45-344,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_bfa363e59321f21d41fe1018f997d2fa @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_2091cd7b7c77c6718795fcf336fb8285 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_bfa363e59321f21d41fe1018f997d2fa @x1 @x2) @x0))
    :qid interpretation_Tm_abs_bfa363e59321f21d41fe1018f997d2fa))
  :named interpretation_Tm_abs_bfa363e59321f21d41fe1018f997d2fa))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_614899ea70c63f281968c3ef3775e082))
   ;; def=FStar.FiniteSet.Base.fsti(343,2-344,60); use=FStar.FiniteSet.Base.fsti(343,2-344,60)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       (HasType @x3 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(344,4-344,60); use=FStar.FiniteSet.Base.fsti(344,4-344,60)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(344,4-344,28); use=FStar.FiniteSet.Base.fsti(344,4-344,28)
       (BoxBool_proj_0
        (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.difference @x0 @x1 @x2)))
       ;; def=FStar.FiniteSet.Base.fsti(344,34-344,60); use=FStar.FiniteSet.Base.fsti(344,34-344,60)
       (and
        ;; def=FStar.FiniteSet.Base.fsti(344,34-344,42); use=FStar.FiniteSet.Base.fsti(344,34-344,42)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
        (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2))))))
     :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.difference @x0 @x1 @x2)))
     :qid l_quant_interp_de1a9cd0b3f101d3adcb7a1b78aa8ba1)))
  :named l_quant_interp_de1a9cd0b3f101d3adcb7a1b78aa8ba1))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.difference_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.difference_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.difference_contains_fact))
  :named typing_FStar.FiniteSet.Base.difference_contains_fact))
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
; typing_Tm_abs_2091cd7b7c77c6718795fcf336fb8285
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,45-344,60); use=FStar.FiniteSet.Base.fsti(343,45-344,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_2091cd7b7c77c6718795fcf336fb8285 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_2091cd7b7c77c6718795fcf336fb8285 @x0 @x1 @x2))
    :qid typing_Tm_abs_2091cd7b7c77c6718795fcf336fb8285))
  :named typing_Tm_abs_2091cd7b7c77c6718795fcf336fb8285))
; typing_Tm_abs_614899ea70c63f281968c3ef3775e082
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_614899ea70c63f281968c3ef3775e082 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_614899ea70c63f281968c3ef3775e082))
; typing_Tm_abs_63708d3e9c8c32873decf0d19ed60fa0
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,33-344,60); use=FStar.FiniteSet.Base.fsti(343,33-344,60)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_63708d3e9c8c32873decf0d19ed60fa0 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_63708d3e9c8c32873decf0d19ed60fa0 @x0))
    :qid typing_Tm_abs_63708d3e9c8c32873decf0d19ed60fa0))
  :named typing_Tm_abs_63708d3e9c8c32873decf0d19ed60fa0))
; typing_Tm_abs_bfa363e59321f21d41fe1018f997d2fa
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,45-344,60); use=FStar.FiniteSet.Base.fsti(343,45-344,60)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_bfa363e59321f21d41fe1018f997d2fa @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_bfa363e59321f21d41fe1018f997d2fa @x0 @x1))
    :qid typing_Tm_abs_bfa363e59321f21d41fe1018f997d2fa))
  :named typing_Tm_abs_bfa363e59321f21d41fe1018f997d2fa))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.difference_contains_fact ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let difference_contains_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(355,2-355,4)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(354,8-354,34); use=FStar.FiniteSet.Base.fst(355,2-355,4)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(354,8-354,34); use=FStar.FiniteSet.Base.fst(355,2-355,4)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(354,8-354,34); use=FStar.FiniteSet.Base.fst(355,2-355,4)
                (FStar.FiniteSet.Base.difference_contains_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(355,2-355,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(355,2-355,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(355,2-355,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(355,2-355,4)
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

; QUERY ID: (FStar.FiniteSet.Base.difference_contains_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.difference_doesnt_include_fact (Dummy_sort) Term)
(declare-fun Tm_abs_1c8efbf7de1b13da0242e727bba831be () Term)
(declare-fun Tm_abs_4d93c5440f8fcd2ec38993132df44093 (Term) Term)
(declare-fun Tm_abs_7be25cd77e2f5cc119425762c06df74e (Term Term) Term)
(declare-fun Tm_abs_eb3abe62f6106a97cb693a786161b424 (Term Term Term) Term)
; Equation for FStar.FiniteSet.Base.difference_doesnt_include_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
     (FStar.FiniteSet.Base.difference_doesnt_include_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_1c8efbf7de1b13da0242e727bba831be))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
      (FStar.FiniteSet.Base.difference_doesnt_include_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.difference_doesnt_include_fact))
  :named defn_equation_FStar.FiniteSet.Base.difference_doesnt_include_fact))
; Equation for FStar.FiniteSet.Base.difference_doesnt_include_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
      (FStar.FiniteSet.Base.difference_doesnt_include_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(352,2-353,47); use=FStar.FiniteSet.Base.fsti(352,2-353,47)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         (HasType @x4 @x1)
         ;; def=FStar.FiniteSet.Base.fsti(353,4-353,12); use=FStar.FiniteSet.Base.fsti(353,4-353,12)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3)))
        (not
         (BoxBool_proj_0
          (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.difference @x1 @x2 @x3)))))
       :pattern
        ((FStar.FiniteSet.Base.difference @x1 @x2 @x3) (FStar.FiniteSet.Base.mem @x1 @x4 @x3))
       :qid equation_FStar.FiniteSet.Base.difference_doesnt_include_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
      (FStar.FiniteSet.Base.difference_doesnt_include_fact @u0))
    :qid equation_FStar.FiniteSet.Base.difference_doesnt_include_fact))
  :named equation_FStar.FiniteSet.Base.difference_doesnt_include_fact))
; interpretation_Tm_abs_1c8efbf7de1b13da0242e727bba831be
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,21-353,47); use=FStar.FiniteSet.Base.fsti(352,21-353,47)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_1c8efbf7de1b13da0242e727bba831be @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_4d93c5440f8fcd2ec38993132df44093 @x0)))
    :pattern ((ApplyTT Tm_abs_1c8efbf7de1b13da0242e727bba831be @x0))
    :qid interpretation_Tm_abs_1c8efbf7de1b13da0242e727bba831be))
  :named interpretation_Tm_abs_1c8efbf7de1b13da0242e727bba831be))
; interpretation_Tm_abs_4d93c5440f8fcd2ec38993132df44093
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,33-353,47); use=FStar.FiniteSet.Base.fsti(352,33-353,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_4d93c5440f8fcd2ec38993132df44093 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_7be25cd77e2f5cc119425762c06df74e @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_4d93c5440f8fcd2ec38993132df44093 @x1) @x0))
    :qid interpretation_Tm_abs_4d93c5440f8fcd2ec38993132df44093))
  :named interpretation_Tm_abs_4d93c5440f8fcd2ec38993132df44093))
; interpretation_Tm_abs_7be25cd77e2f5cc119425762c06df74e
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,45-353,47); use=FStar.FiniteSet.Base.fsti(352,45-353,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_7be25cd77e2f5cc119425762c06df74e @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_eb3abe62f6106a97cb693a786161b424 @x1 @x0 @x2)))
    :pattern ((ApplyTT (Tm_abs_7be25cd77e2f5cc119425762c06df74e @x1 @x2) @x0))
    :qid interpretation_Tm_abs_7be25cd77e2f5cc119425762c06df74e))
  :named interpretation_Tm_abs_7be25cd77e2f5cc119425762c06df74e))
; interpretation_Tm_abs_eb3abe62f6106a97cb693a786161b424
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,45-353,47); use=FStar.FiniteSet.Base.fsti(352,45-353,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_eb3abe62f6106a97cb693a786161b424 @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t
       (Prims.op_Negation
        (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.difference @x1 @x3 @x2))))))
    :pattern ((ApplyTT (Tm_abs_eb3abe62f6106a97cb693a786161b424 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_eb3abe62f6106a97cb693a786161b424))
  :named interpretation_Tm_abs_eb3abe62f6106a97cb693a786161b424))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_1c8efbf7de1b13da0242e727bba831be))
   ;; def=FStar.FiniteSet.Base.fsti(352,2-353,47); use=FStar.FiniteSet.Base.fsti(352,2-353,47)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       (HasType @x3 @x0)
       ;; def=FStar.FiniteSet.Base.fsti(353,4-353,12); use=FStar.FiniteSet.Base.fsti(353,4-353,12)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))
      (not
       (BoxBool_proj_0
        (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.difference @x0 @x1 @x2)))))
     :pattern ((FStar.FiniteSet.Base.difference @x0 @x1 @x2) (FStar.FiniteSet.Base.mem @x0 @x3 @x2))
     :qid l_quant_interp_4a0f12c27d6a23525b55965f3b5635cb)))
  :named l_quant_interp_4a0f12c27d6a23525b55965f3b5635cb))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.difference_doesnt_include_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.difference_doesnt_include_fact @u0))
    :qid typing_FStar.FiniteSet.Base.difference_doesnt_include_fact))
  :named typing_FStar.FiniteSet.Base.difference_doesnt_include_fact))
; typing_Tm_abs_1c8efbf7de1b13da0242e727bba831be
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_1c8efbf7de1b13da0242e727bba831be Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_1c8efbf7de1b13da0242e727bba831be))
; typing_Tm_abs_4d93c5440f8fcd2ec38993132df44093
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,33-353,47); use=FStar.FiniteSet.Base.fsti(352,33-353,47)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_4d93c5440f8fcd2ec38993132df44093 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_4d93c5440f8fcd2ec38993132df44093 @x0))
    :qid typing_Tm_abs_4d93c5440f8fcd2ec38993132df44093))
  :named typing_Tm_abs_4d93c5440f8fcd2ec38993132df44093))
; typing_Tm_abs_7be25cd77e2f5cc119425762c06df74e
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,45-353,47); use=FStar.FiniteSet.Base.fsti(352,45-353,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_7be25cd77e2f5cc119425762c06df74e @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_7be25cd77e2f5cc119425762c06df74e @x0 @x1))
    :qid typing_Tm_abs_7be25cd77e2f5cc119425762c06df74e))
  :named typing_Tm_abs_7be25cd77e2f5cc119425762c06df74e))
; typing_Tm_abs_eb3abe62f6106a97cb693a786161b424
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,45-353,47); use=FStar.FiniteSet.Base.fsti(352,45-353,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_eb3abe62f6106a97cb693a786161b424 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_eb3abe62f6106a97cb693a786161b424 @x0 @x1 @x2))
    :qid typing_Tm_abs_eb3abe62f6106a97cb693a786161b424))
  :named typing_Tm_abs_eb3abe62f6106a97cb693a786161b424))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.difference_doesnt_include_fact ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let difference_doesnt_include_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(359,2-359,4)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(358,8-358,40); use=FStar.FiniteSet.Base.fst(359,2-359,4)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(358,8-358,40); use=FStar.FiniteSet.Base.fst(359,2-359,4)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(358,8-358,40); use=FStar.FiniteSet.Base.fst(359,2-359,4)
                (FStar.FiniteSet.Base.difference_doesnt_include_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(359,2-359,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(359,2-359,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(359,2-359,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(359,2-359,4)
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

; QUERY ID: (FStar.FiniteSet.Base.difference_doesnt_include_lemma, 1)
; STATUS: unsat
