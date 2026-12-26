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

(declare-fun FStar.FiniteSet.Base.difference (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.difference_lists (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.difference_lists.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.emptyset (Term) Term)
(declare-fun FStar.FiniteSet.Base.has_elements (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.insert (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.insert_remove_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.intro_set (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.list_nonrepeating (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.FiniteSet.Base.mem (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.remove (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.remove_repeats (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.remove_repeats.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.FiniteSet.Base.set (Term) Term)
(declare-fun FStar.FiniteSet.Base.set_as_list (Term Term) Term)
(declare-fun FStar.FiniteSet.Base.singleton (Term Term) Term)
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
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_imp (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_002d73c928634d063f5655cba73a1565 () Term)
(declare-fun Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa (Term) Term)
(declare-fun Tm_abs_180cc1886254ce28eafaf86af905fd12 (Term Term Term) Term)
(declare-fun Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 (Term) Term)
(declare-fun Tm_abs_4b551b2766a7730315b1be7178d9e59b (Term Term) Term)
(declare-fun Tm_abs_7d099ab2ab53a650ecd3b630be1b6e8c (Term Term Term) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_d0c1872cb76d9052828b414bb0a6d0ed (Term Term) Term)
(declare-fun Tm_abs_d64f006d1533aff2229ec0bf8d62da4b (Term) Term)
(declare-fun Tm_abs_ead0e3e52a5ad44855d4bc3f4c64ea19 (Term Term Term) Term)
(declare-fun Tm_abs_f14d445b5431e2ba3452fa9e1ce821cd (Term Term Term) Term)
; s: set a -> Prims.GTot prop
(declare-fun Tm_arrow_02e66b651ee6f98be8e6f33408e7630d (Term) Term)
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
; a: eqtype -> Prims.GTot prop
(declare-fun Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f () Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; xs: list a -> prop
(declare-fun Tm_arrow_fee5f54c940342a0686fd52c28a13b14 (Term) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 (Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_6f7ed314c16302398e68803a14017f08 (Universe Term) Term)
(declare-fun Tm_refine_7c3f426ba03699ad4958bfc9f90cefa0 (Term) Term)
(declare-fun Tm_refine_891dcd33b24a868e30cc4313b9584bd3 (Term Term Term) Term)
(declare-fun Tm_refine_93385fd564e93508d7fc4407b96209d3 (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a7ba9e3195d52b36dedc83e41bd4dc4a (Term Term) Term)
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
; Equation for FStar.FiniteSet.Base.insert_remove_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
     (FStar.FiniteSet.Base.insert_remove_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_002d73c928634d063f5655cba73a1565))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
      (FStar.FiniteSet.Base.insert_remove_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.insert_remove_fact))
  :named defn_equation_FStar.FiniteSet.Base.insert_remove_fact))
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
; Equation for FStar.FiniteSet.Base.insert_remove_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
      (FStar.FiniteSet.Base.insert_remove_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(408,2-409,49); use=FStar.FiniteSet.Base.fsti(408,2-409,49)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 @x1)
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         ;; def=FStar.FiniteSet.Base.fsti(409,4-409,18); use=FStar.FiniteSet.Base.fsti(409,4-409,18)
         (= (FStar.FiniteSet.Base.mem @x1 @x2 @x3) (BoxBool true)))
        ;; def=FStar.FiniteSet.Base.fsti(409,23-409,49); use=FStar.FiniteSet.Base.fsti(409,23-409,49)
        (= (FStar.FiniteSet.Base.insert @x1 @x2 (FStar.FiniteSet.Base.remove @x1 @x2 @x3)) @x3))
       :pattern ((FStar.FiniteSet.Base.insert @x1 @x2 (FStar.FiniteSet.Base.remove @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.insert_remove_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
      (FStar.FiniteSet.Base.insert_remove_fact @u0))
    :qid equation_FStar.FiniteSet.Base.insert_remove_fact))
  :named equation_FStar.FiniteSet.Base.insert_remove_fact))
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
; Equation for FStar.FiniteSet.Base.remove
;;; Fact-ids: Name FStar.FiniteSet.Base.remove; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(144,4-144,10); use=FStar.FiniteSet.Base.fsti(144,4-144,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.remove @x0 @x1 @x2)
     (FStar.FiniteSet.Base.difference @x0 @x2 (FStar.FiniteSet.Base.singleton @x0 @x1)))
    :pattern ((FStar.FiniteSet.Base.remove @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.remove))
  :named equation_FStar.FiniteSet.Base.remove))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
; interpretation_Tm_abs_002d73c928634d063f5655cba73a1565
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(408,21-409,49); use=FStar.FiniteSet.Base.fsti(408,21-409,49)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_002d73c928634d063f5655cba73a1565 @x0)
     (Prims.l_Forall U_zero @x0 (Tm_abs_d64f006d1533aff2229ec0bf8d62da4b @x0)))
    :pattern ((ApplyTT Tm_abs_002d73c928634d063f5655cba73a1565 @x0))
    :qid interpretation_Tm_abs_002d73c928634d063f5655cba73a1565))
  :named interpretation_Tm_abs_002d73c928634d063f5655cba73a1565))
; interpretation_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa
;;; Fact-ids: Name FStar.FiniteSet.Base.emptyset; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(79,65-79,70); use=FStar.FiniteSet.Base.fst(79,65-79,70)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x1) @x0) (BoxBool false))
    :pattern ((ApplyTT (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x1) @x0))
    :qid interpretation_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
  :named interpretation_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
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
; interpretation_Tm_abs_4b551b2766a7730315b1be7178d9e59b
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(408,28-409,49); use=FStar.FiniteSet.Base.fsti(408,28-409,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_4b551b2766a7730315b1be7178d9e59b @x1 @x2) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_Equality Prims.bool (FStar.FiniteSet.Base.mem @x1 @x2 @x0) (BoxBool true)))
      (Prims.eq2
       U_zero
       (FStar.FiniteSet.Base.set @x1)
       (FStar.FiniteSet.Base.insert @x1 @x2 (FStar.FiniteSet.Base.remove @x1 @x2 @x0))
       @x0)))
    :pattern ((ApplyTT (Tm_abs_4b551b2766a7730315b1be7178d9e59b @x1 @x2) @x0))
    :qid interpretation_Tm_abs_4b551b2766a7730315b1be7178d9e59b))
  :named interpretation_Tm_abs_4b551b2766a7730315b1be7178d9e59b))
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
; interpretation_Tm_abs_d64f006d1533aff2229ec0bf8d62da4b
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(408,28-409,49); use=FStar.FiniteSet.Base.fsti(408,28-409,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_d64f006d1533aff2229ec0bf8d62da4b @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_4b551b2766a7730315b1be7178d9e59b @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_d64f006d1533aff2229ec0bf8d62da4b @x1) @x0))
    :qid interpretation_Tm_abs_d64f006d1533aff2229ec0bf8d62da4b))
  :named interpretation_Tm_abs_d64f006d1533aff2229ec0bf8d62da4b))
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
; kinding_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(175,25-175,30); use=FStar.FiniteSet.Base.fsti(175,21-175,31)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d))
  :named kinding_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d))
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
; kinding_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f))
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
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_002d73c928634d063f5655cba73a1565))
   ;; def=FStar.FiniteSet.Base.fsti(408,2-409,49); use=FStar.FiniteSet.Base.fsti(408,2-409,49)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 @x0)
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       ;; def=FStar.FiniteSet.Base.fsti(409,4-409,18); use=FStar.FiniteSet.Base.fsti(409,4-409,18)
       (= (FStar.FiniteSet.Base.mem @x0 @x1 @x2) (BoxBool true)))
      ;; def=FStar.FiniteSet.Base.fsti(409,23-409,49); use=FStar.FiniteSet.Base.fsti(409,23-409,49)
      (= (FStar.FiniteSet.Base.insert @x0 @x1 (FStar.FiniteSet.Base.remove @x0 @x1 @x2)) @x2))
     :pattern ((FStar.FiniteSet.Base.insert @x0 @x1 (FStar.FiniteSet.Base.remove @x0 @x1 @x2)))
     :qid l_quant_interp_4fb9201b5f74ea1c52b5a3bead127c09)))
  :named l_quant_interp_4fb9201b5f74ea1c52b5a3bead127c09))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_remove_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_remove_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_remove_fact))
  :named typing_FStar.FiniteSet.Base.insert_remove_fact))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.remove; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(144,4-144,10); use=FStar.FiniteSet.Base.fsti(144,4-144,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.remove @x0 @x1 @x2) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.remove @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.remove))
  :named typing_FStar.FiniteSet.Base.remove))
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
; typing_Tm_abs_002d73c928634d063f5655cba73a1565
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_002d73c928634d063f5655cba73a1565 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_002d73c928634d063f5655cba73a1565))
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
; typing_Tm_abs_4b551b2766a7730315b1be7178d9e59b
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(408,28-409,49); use=FStar.FiniteSet.Base.fsti(408,28-409,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_4b551b2766a7730315b1be7178d9e59b @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_4b551b2766a7730315b1be7178d9e59b @x0 @x1))
    :qid typing_Tm_abs_4b551b2766a7730315b1be7178d9e59b))
  :named typing_Tm_abs_4b551b2766a7730315b1be7178d9e59b))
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
; typing_Tm_abs_d64f006d1533aff2229ec0bf8d62da4b
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(408,28-409,49); use=FStar.FiniteSet.Base.fsti(408,28-409,49)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_d64f006d1533aff2229ec0bf8d62da4b @x0)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_d64f006d1533aff2229ec0bf8d62da4b @x0))
    :qid typing_Tm_abs_d64f006d1533aff2229ec0bf8d62da4b))
  :named typing_Tm_abs_d64f006d1533aff2229ec0bf8d62da4b))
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
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_36e2c8286c377f932095f33c86d47f81 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(430,2-433,39); use=FStar.FiniteSet.Base.fst(430,2-433,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_36e2c8286c377f932095f33c86d47f81 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_36e2c8286c377f932095f33c86d47f81 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_36e2c8286c377f932095f33c86d47f81))
  :named refinement_kinding_Tm_refine_36e2c8286c377f932095f33c86d47f81))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(430,2-433,39); use=FStar.FiniteSet.Base.fst(430,2-433,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_36e2c8286c377f932095f33c86d47f81 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(430,2-433,39); use=FStar.FiniteSet.Base.fst(430,2-433,39)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 @x2)
          (HasType @x4 (FStar.FiniteSet.Base.set @x2))
          ;; def=FStar.FiniteSet.Base.fst(430,50-430,64); use=FStar.FiniteSet.Base.fst(430,2-433,39)
          (= (FStar.FiniteSet.Base.mem @x2 @x3 @x4) (BoxBool true)))
         ;; def=FStar.FiniteSet.Base.fst(430,69-430,95); use=FStar.FiniteSet.Base.fst(430,2-433,39)
         (= (FStar.FiniteSet.Base.insert @x2 @x3 (FStar.FiniteSet.Base.remove @x2 @x3 @x4)) @x4))
        :qid refinement_interpretation_Tm_refine_36e2c8286c377f932095f33c86d47f81.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_36e2c8286c377f932095f33c86d47f81 @x2)))
    :qid refinement_interpretation_Tm_refine_36e2c8286c377f932095f33c86d47f81))
  :named refinement_interpretation_Tm_refine_36e2c8286c377f932095f33c86d47f81))
; haseq for Tm_refine_36e2c8286c377f932095f33c86d47f81
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(430,2-433,39); use=FStar.FiniteSet.Base.fst(430,2-433,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_36e2c8286c377f932095f33c86d47f81 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_36e2c8286c377f932095f33c86d47f81 @x0))))
    :qid haseqTm_refine_36e2c8286c377f932095f33c86d47f81))
  :named haseqTm_refine_36e2c8286c377f932095f33c86d47f81))
; x: eqtype -> squash (forall (x: x) (s: set x). mem x s = true ==> insert x (remove x s) == s)
(declare-fun Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc () Term)
; kinding_Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(430,23-430,29); use=FStar.FiniteSet.Base.fst(430,2-433,39)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc))
; interpretation_Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(430,23-430,29); use=FStar.FiniteSet.Base.fst(430,2-433,39)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc)
     (and
      ;; def=FStar.FiniteSet.Base.fst(430,23-430,29); use=FStar.FiniteSet.Base.fst(430,2-433,39)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_36e2c8286c377f932095f33c86d47f81 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc))
(declare-fun Tm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(430,2-433,39)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(430,2-433,39)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.eqtype)
         ;; def=FStar.FiniteSet.Base.fst(430,2-433,39); use=FStar.FiniteSet.Base.fst(430,2-433,39)
         (forall ((@x3 Term) (@x4 Term))
          (! (implies
            (and
             (HasType @x3 @x2)
             (HasType @x4 (FStar.FiniteSet.Base.set @x2))
             ;; def=FStar.FiniteSet.Base.fst(430,50-430,64); use=FStar.FiniteSet.Base.fst(430,2-433,39)
             (= (FStar.FiniteSet.Base.mem @x2 @x3 @x4) (BoxBool true)))
            ;; def=FStar.FiniteSet.Base.fst(430,69-430,95); use=FStar.FiniteSet.Base.fst(430,2-433,39)
            (= (FStar.FiniteSet.Base.insert @x2 @x3 (FStar.FiniteSet.Base.remove @x2 @x3 @x4)) @x4))
           :qid refinement_interpretation_Tm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c.2)))
        :qid refinement_interpretation_Tm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c))
    :qid refinement_interpretation_Tm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c))
  :named refinement_interpretation_Tm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c))
; haseq for Tm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c))

; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.FiniteSet.Base.insert_remove_fact ==> p pure_result) ==>
;     (forall (a: Prims.eqtype).
;         (* - Could not prove post-condition *)
;         forall (x: a).
;           (* - Could not prove post-condition *)
;           forall (s: FStar.FiniteSet.Base.set a).
;             (* - Could not prove post-condition *)
;             forall (_: Prims.squash (FStar.FiniteSet.Base.mem x s = true)).
;               (* - Could not prove post-condition *) FStar.FiniteSet.Base.mem x s) /\
;     (forall (any_result:
;         (x: Prims.eqtype
;             -> Prims.squash (forall (x: x) (s: FStar.FiniteSet.Base.set x).
;                     FStar.FiniteSet.Base.mem x s = true ==>
;                     FStar.FiniteSet.Base.insert x (FStar.FiniteSet.Base.remove x s) == s)))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype) (x: x) (s: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.mem x s = true ==>
;               FStar.FiniteSet.Base.insert x (FStar.FiniteSet.Base.remove x s) == s))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype) (x: x) (s: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.mem x s = true ==>
;               FStar.FiniteSet.Base.insert x (FStar.FiniteSet.Base.remove x s) == s)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let insert_remove_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(430,2-433,39)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(429,8-429,28); use=FStar.FiniteSet.Base.fst(430,2-433,39)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(429,8-429,28); use=FStar.FiniteSet.Base.fst(430,2-433,39)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(429,8-429,28); use=FStar.FiniteSet.Base.fst(430,2-433,39)
                (FStar.FiniteSet.Base.insert_remove_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(430,2-433,39)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(430,2-433,39)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(430,2-433,39)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(430,2-433,39)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(430,2-433,39)
         (and
          ;; def=FStar.FiniteSet.Base.fst(430,2-433,39); use=FStar.FiniteSet.Base.fst(430,2-433,39)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.eqtype)
             ;; def=FStar.FiniteSet.Base.fst(430,2-433,39); use=FStar.FiniteSet.Base.fst(430,2-433,39)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 @x2)
                ;; def=FStar.FiniteSet.Base.fst(430,2-433,39); use=FStar.FiniteSet.Base.fst(430,2-433,39)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 (FStar.FiniteSet.Base.set @x2))
                   ;; def=FStar.FiniteSet.Base.fst(432,4-433,39); use=FStar.FiniteSet.Base.fst(432,4-433,39)
                   (forall ((@x5 Term))
                    (! (implies
                      (HasType
                       @x5
                       (Prims.squash
                        (Prims.b2t
                         (Prims.op_Equality
                          Prims.bool
                          (FStar.FiniteSet.Base.mem @x2 @x3 @x4)
                          (BoxBool true)))))
                      ;; def=FStar.FiniteSet.Base.fst(422,18-422,25); use=FStar.FiniteSet.Base.fst(433,13-433,33)
                      (or
                       label_3
                       ;; def=FStar.FiniteSet.Base.fst(422,18-422,25); use=FStar.FiniteSet.Base.fst(433,13-433,33)
                       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x2 @x3 @x4))))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(430,2-433,39)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Tm_arrow_fcedb456dbdce73ba730ea84d39bedcc)
             ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(430,2-433,39)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Tm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c)
                ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(430,2-433,39)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 Tm_refine_6466d0dc80efc0985b3e9fafdfb1ff6c)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(430,2-433,39)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(430,2-433,39)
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FiniteSet.Base.insert_remove_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (a: Prims.eqtype) (x: a) (s: FStar.FiniteSet.Base.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.FiniteSet.Base.mem x s = false /\
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.remove x (FStar.FiniteSet.Base.insert x s) == s ==> p pure_result) ==>
;     FStar.FunctionalExtensionality.feq s
;       (FStar.FiniteSet.Base.remove x (FStar.FiniteSet.Base.insert x s)) /\
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalExtensionality.feq s
;           (FStar.FiniteSet.Base.remove x (FStar.FiniteSet.Base.insert x s)) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let remove_insert_helper’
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
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.FiniteSet.Base.fst(436,18-436,33); use=FStar.FiniteSet.Base.fst(438,2-438,40)
          (= (FStar.FiniteSet.Base.mem @x0 @x1 @x2) (BoxBool false))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(438,2-438,40)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(437,18-437,44); use=FStar.FiniteSet.Base.fst(438,2-438,40)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(437,18-437,44); use=FStar.FiniteSet.Base.fst(438,2-438,40)
               (=
                (FStar.FiniteSet.Base.remove @x0 @x1 (FStar.FiniteSet.Base.insert @x0 @x1 @x2))
                @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(438,2-438,40)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(438,2-438,40)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(438,2-438,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(438,2-438,40)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.FiniteSet.Base.fst(438,2-438,40)
         (and
          ;; def=FStar.FiniteSet.Base.fst(438,9-438,40); use=FStar.FiniteSet.Base.fst(438,9-438,40)
          (or
           label_3
           ;; def=FStar.FiniteSet.Base.fst(438,9-438,40); use=FStar.FiniteSet.Base.fst(438,9-438,40)
           (Valid
            ;; def=FStar.FiniteSet.Base.fst(438,9-438,40); use=FStar.FiniteSet.Base.fst(438,9-438,40)
            (FStar.FunctionalExtensionality.feq
             U_zero
             U_zero
             @x0
             (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
             @x2
             (FStar.FiniteSet.Base.remove @x0 @x1 (FStar.FiniteSet.Base.insert @x0 @x1 @x2)))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(438,2-438,40)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=FStar.FiniteSet.Base.fst(438,9-438,40); use=FStar.FiniteSet.Base.fst(438,2-438,8)
              (Valid
               ;; def=FStar.FiniteSet.Base.fst(438,9-438,40); use=FStar.FiniteSet.Base.fst(438,2-438,8)
               (FStar.FunctionalExtensionality.feq
                U_zero
                U_zero
                @x0
                (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
                @x2
                (FStar.FiniteSet.Base.remove @x0 @x1 (FStar.FiniteSet.Base.insert @x0 @x1 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(438,2-438,40)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(438,2-438,40)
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FiniteSet.Base.remove_insert_helper, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.remove_insert_fact (Dummy_sort) Term)
(declare-fun Tm_abs_15c1e5bd936b90d419abb1ff370598f5 (Term) Term)
(declare-fun Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a (Term Term) Term)
(declare-fun Tm_abs_a8ceb1e4480f23925305c6501a006416 () Term)
; Equation for FStar.FiniteSet.Base.remove_insert_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
     (FStar.FiniteSet.Base.remove_insert_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_a8ceb1e4480f23925305c6501a006416))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
      (FStar.FiniteSet.Base.remove_insert_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.remove_insert_fact))
  :named defn_equation_FStar.FiniteSet.Base.remove_insert_fact))
; Equation for FStar.FiniteSet.Base.remove_insert_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
      (FStar.FiniteSet.Base.remove_insert_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(412,2-413,50); use=FStar.FiniteSet.Base.fsti(412,2-413,50)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 @x1)
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         ;; def=FStar.FiniteSet.Base.fsti(413,4-413,19); use=FStar.FiniteSet.Base.fsti(413,4-413,19)
         (= (FStar.FiniteSet.Base.mem @x1 @x2 @x3) (BoxBool false)))
        ;; def=FStar.FiniteSet.Base.fsti(413,24-413,50); use=FStar.FiniteSet.Base.fsti(413,24-413,50)
        (= (FStar.FiniteSet.Base.remove @x1 @x2 (FStar.FiniteSet.Base.insert @x1 @x2 @x3)) @x3))
       :pattern ((FStar.FiniteSet.Base.remove @x1 @x2 (FStar.FiniteSet.Base.insert @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.remove_insert_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
      (FStar.FiniteSet.Base.remove_insert_fact @u0))
    :qid equation_FStar.FiniteSet.Base.remove_insert_fact))
  :named equation_FStar.FiniteSet.Base.remove_insert_fact))
; interpretation_Tm_abs_15c1e5bd936b90d419abb1ff370598f5
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(412,28-413,50); use=FStar.FiniteSet.Base.fsti(412,28-413,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_15c1e5bd936b90d419abb1ff370598f5 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_15c1e5bd936b90d419abb1ff370598f5 @x1) @x0))
    :qid interpretation_Tm_abs_15c1e5bd936b90d419abb1ff370598f5))
  :named interpretation_Tm_abs_15c1e5bd936b90d419abb1ff370598f5))
; interpretation_Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(412,28-413,50); use=FStar.FiniteSet.Base.fsti(412,28-413,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a @x1 @x2) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_Equality Prims.bool (FStar.FiniteSet.Base.mem @x1 @x2 @x0) (BoxBool false)))
      (Prims.eq2
       U_zero
       (FStar.FiniteSet.Base.set @x1)
       (FStar.FiniteSet.Base.remove @x1 @x2 (FStar.FiniteSet.Base.insert @x1 @x2 @x0))
       @x0)))
    :pattern ((ApplyTT (Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a @x1 @x2) @x0))
    :qid interpretation_Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a))
  :named interpretation_Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a))
; interpretation_Tm_abs_a8ceb1e4480f23925305c6501a006416
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(412,21-413,50); use=FStar.FiniteSet.Base.fsti(412,21-413,50)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_a8ceb1e4480f23925305c6501a006416 @x0)
     (Prims.l_Forall U_zero @x0 (Tm_abs_15c1e5bd936b90d419abb1ff370598f5 @x0)))
    :pattern ((ApplyTT Tm_abs_a8ceb1e4480f23925305c6501a006416 @x0))
    :qid interpretation_Tm_abs_a8ceb1e4480f23925305c6501a006416))
  :named interpretation_Tm_abs_a8ceb1e4480f23925305c6501a006416))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_a8ceb1e4480f23925305c6501a006416))
   ;; def=FStar.FiniteSet.Base.fsti(412,2-413,50); use=FStar.FiniteSet.Base.fsti(412,2-413,50)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 @x0)
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       ;; def=FStar.FiniteSet.Base.fsti(413,4-413,19); use=FStar.FiniteSet.Base.fsti(413,4-413,19)
       (= (FStar.FiniteSet.Base.mem @x0 @x1 @x2) (BoxBool false)))
      ;; def=FStar.FiniteSet.Base.fsti(413,24-413,50); use=FStar.FiniteSet.Base.fsti(413,24-413,50)
      (= (FStar.FiniteSet.Base.remove @x0 @x1 (FStar.FiniteSet.Base.insert @x0 @x1 @x2)) @x2))
     :pattern ((FStar.FiniteSet.Base.remove @x0 @x1 (FStar.FiniteSet.Base.insert @x0 @x1 @x2)))
     :qid l_quant_interp_958d8ae5c245a36a3e450e4f470ceb49)))
  :named l_quant_interp_958d8ae5c245a36a3e450e4f470ceb49))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.remove_insert_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.remove_insert_fact @u0))
    :qid typing_FStar.FiniteSet.Base.remove_insert_fact))
  :named typing_FStar.FiniteSet.Base.remove_insert_fact))
; typing_Tm_abs_15c1e5bd936b90d419abb1ff370598f5
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(412,28-413,50); use=FStar.FiniteSet.Base.fsti(412,28-413,50)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_15c1e5bd936b90d419abb1ff370598f5 @x0)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_15c1e5bd936b90d419abb1ff370598f5 @x0))
    :qid typing_Tm_abs_15c1e5bd936b90d419abb1ff370598f5))
  :named typing_Tm_abs_15c1e5bd936b90d419abb1ff370598f5))
; typing_Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(412,28-413,50); use=FStar.FiniteSet.Base.fsti(412,28-413,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a @x0 @x1))
    :qid typing_Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a))
  :named typing_Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a))
; typing_Tm_abs_a8ceb1e4480f23925305c6501a006416
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_a8ceb1e4480f23925305c6501a006416 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_a8ceb1e4480f23925305c6501a006416))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(442,2-444,36); use=FStar.FiniteSet.Base.fst(442,2-444,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294))
  :named refinement_kinding_Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(442,2-444,36); use=FStar.FiniteSet.Base.fst(442,2-444,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(442,2-444,36); use=FStar.FiniteSet.Base.fst(442,2-444,36)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 @x2)
          (HasType @x4 (FStar.FiniteSet.Base.set @x2))
          ;; def=FStar.FiniteSet.Base.fst(442,50-442,65); use=FStar.FiniteSet.Base.fst(442,2-444,36)
          (= (FStar.FiniteSet.Base.mem @x2 @x3 @x4) (BoxBool false)))
         ;; def=FStar.FiniteSet.Base.fst(442,70-442,96); use=FStar.FiniteSet.Base.fst(442,2-444,36)
         (= (FStar.FiniteSet.Base.remove @x2 @x3 (FStar.FiniteSet.Base.insert @x2 @x3 @x4)) @x4))
        :qid refinement_interpretation_Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294 @x2)))
    :qid refinement_interpretation_Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294))
  :named refinement_interpretation_Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294))
; haseq for Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(442,2-444,36); use=FStar.FiniteSet.Base.fst(442,2-444,36)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294 @x0))))
    :qid haseqTm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294))
  :named haseqTm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294))
; x: eqtype -> squash (forall (x: x) (s: set x). mem x s = false ==> remove x (insert x s) == s)
(declare-fun Tm_arrow_ed7cde7208b49a50b86a85ba7739483f () Term)
; kinding_Tm_arrow_ed7cde7208b49a50b86a85ba7739483f
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_ed7cde7208b49a50b86a85ba7739483f (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_ed7cde7208b49a50b86a85ba7739483f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(442,23-442,29); use=FStar.FiniteSet.Base.fst(442,2-444,36)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_ed7cde7208b49a50b86a85ba7739483f)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_ed7cde7208b49a50b86a85ba7739483f))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_ed7cde7208b49a50b86a85ba7739483f))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_ed7cde7208b49a50b86a85ba7739483f))
; interpretation_Tm_arrow_ed7cde7208b49a50b86a85ba7739483f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(442,23-442,29); use=FStar.FiniteSet.Base.fst(442,2-444,36)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ed7cde7208b49a50b86a85ba7739483f)
     (and
      ;; def=FStar.FiniteSet.Base.fst(442,23-442,29); use=FStar.FiniteSet.Base.fst(442,2-444,36)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_f3a6b0c2523c5f9b51d9b6982fbbf294 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_ed7cde7208b49a50b86a85ba7739483f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_ed7cde7208b49a50b86a85ba7739483f))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_ed7cde7208b49a50b86a85ba7739483f))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_ed7cde7208b49a50b86a85ba7739483f))
(declare-fun Tm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(442,2-444,36)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(442,2-444,36)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.eqtype)
         ;; def=FStar.FiniteSet.Base.fst(442,2-444,36); use=FStar.FiniteSet.Base.fst(442,2-444,36)
         (forall ((@x3 Term) (@x4 Term))
          (! (implies
            (and
             (HasType @x3 @x2)
             (HasType @x4 (FStar.FiniteSet.Base.set @x2))
             ;; def=FStar.FiniteSet.Base.fst(442,50-442,65); use=FStar.FiniteSet.Base.fst(442,2-444,36)
             (= (FStar.FiniteSet.Base.mem @x2 @x3 @x4) (BoxBool false)))
            ;; def=FStar.FiniteSet.Base.fst(442,70-442,96); use=FStar.FiniteSet.Base.fst(442,2-444,36)
            (= (FStar.FiniteSet.Base.remove @x2 @x3 (FStar.FiniteSet.Base.insert @x2 @x3 @x4)) @x4))
           :qid refinement_interpretation_Tm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc.2)))
        :qid refinement_interpretation_Tm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc))
    :qid refinement_interpretation_Tm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc))
  :named refinement_interpretation_Tm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc))
; haseq for Tm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc))

; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.FiniteSet.Base.remove_insert_fact ==> p pure_result) ==>
;     (forall (a: Prims.eqtype).
;         (* - Could not prove post-condition *)
;         forall (x: a).
;           (* - Could not prove post-condition *)
;           forall (s: FStar.FiniteSet.Base.set a).
;             (* - Could not prove post-condition *)
;             forall (_: Prims.squash (FStar.FiniteSet.Base.mem x s = false)).
;               (* - Could not prove post-condition *) FStar.FiniteSet.Base.mem x s = false) /\
;     (forall (any_result:
;         (x: Prims.eqtype
;             -> Prims.squash (forall (x: x) (s: FStar.FiniteSet.Base.set x).
;                     FStar.FiniteSet.Base.mem x s = false ==>
;                     FStar.FiniteSet.Base.remove x (FStar.FiniteSet.Base.insert x s) == s)))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype) (x: x) (s: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.mem x s = false ==>
;               FStar.FiniteSet.Base.remove x (FStar.FiniteSet.Base.insert x s) == s))
;         (any_result:
;         Prims.squash (forall (x: Prims.eqtype) (x: x) (s: FStar.FiniteSet.Base.set x).
;               FStar.FiniteSet.Base.mem x s = false ==>
;               FStar.FiniteSet.Base.remove x (FStar.FiniteSet.Base.insert x s) == s)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let remove_insert_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(442,2-444,36)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(441,8-441,28); use=FStar.FiniteSet.Base.fst(442,2-444,36)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(441,8-441,28); use=FStar.FiniteSet.Base.fst(442,2-444,36)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(441,8-441,28); use=FStar.FiniteSet.Base.fst(442,2-444,36)
                (FStar.FiniteSet.Base.remove_insert_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(442,2-444,36)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(442,2-444,36)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(442,2-444,36)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(442,2-444,36)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(442,2-444,36)
         (and
          ;; def=FStar.FiniteSet.Base.fst(442,2-444,36); use=FStar.FiniteSet.Base.fst(442,2-444,36)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.eqtype)
             ;; def=FStar.FiniteSet.Base.fst(442,2-444,36); use=FStar.FiniteSet.Base.fst(442,2-444,36)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 @x2)
                ;; def=FStar.FiniteSet.Base.fst(442,2-444,36); use=FStar.FiniteSet.Base.fst(442,2-444,36)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 (FStar.FiniteSet.Base.set @x2))
                   ;; def=FStar.FiniteSet.Base.fst(443,7-444,36); use=FStar.FiniteSet.Base.fst(443,7-444,36)
                   (forall ((@x5 Term))
                    (! (implies
                      (HasType
                       @x5
                       (Prims.squash
                        (Prims.b2t
                         (Prims.op_Equality
                          Prims.bool
                          (FStar.FiniteSet.Base.mem @x2 @x3 @x4)
                          (BoxBool false)))))
                      ;; def=FStar.FiniteSet.Base.fst(436,18-436,33); use=FStar.FiniteSet.Base.fst(444,10-444,30)
                      (or
                       label_3
                       ;; def=FStar.FiniteSet.Base.fst(436,18-436,33); use=FStar.FiniteSet.Base.fst(444,10-444,30)
                       (= (FStar.FiniteSet.Base.mem @x2 @x3 @x4) (BoxBool false))))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(442,2-444,36)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Tm_arrow_ed7cde7208b49a50b86a85ba7739483f)
             ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(442,2-444,36)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Tm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc)
                ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(442,2-444,36)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 Tm_refine_ea6c64cd0c5b0a1c9e0d7be9e81ec1fc)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(442,2-444,36)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(442,2-444,36)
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FiniteSet.Base.remove_insert_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.cardinality (Term Term) Term)
(declare-fun FStar.FiniteSet.Base.cardinality@tok () Term)
(declare-fun FStar.FiniteSet.Base.set_as_list_cardinality_fact (Dummy_sort) Term)
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043 () Term)
(declare-fun Tm_abs_d323499f3ec7f3919402fd3516eca35e (Term) Term)
; s: set a -> Prims.GTot nat
(declare-fun Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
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
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Equation for FStar.FiniteSet.Base.set_as_list_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
     (FStar.FiniteSet.Base.set_as_list_cardinality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
      (FStar.FiniteSet.Base.set_as_list_cardinality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.set_as_list_cardinality_fact))
  :named defn_equation_FStar.FiniteSet.Base.set_as_list_cardinality_fact))
; Equation for FStar.FiniteSet.Base.set_as_list_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
      (FStar.FiniteSet.Base.set_as_list_cardinality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(416,2-417,46); use=FStar.FiniteSet.Base.fsti(416,2-417,46)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 Prims.eqtype) (HasType @x2 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(417,4-417,46); use=FStar.FiniteSet.Base.fsti(417,4-417,46)
        (=
         (FStar.List.Tot.Base.length U_zero @x1 (FStar.FiniteSet.Base.set_as_list @x1 @x2))
         (FStar.FiniteSet.Base.cardinality @x1 @x2)))
       :pattern
        ((FStar.List.Tot.Base.length.fuel_instrumented
          ZFuel
          U_zero
          @x1
          (FStar.FiniteSet.Base.set_as_list @x1 @x2)))
       :qid equation_FStar.FiniteSet.Base.set_as_list_cardinality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
      (FStar.FiniteSet.Base.set_as_list_cardinality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.set_as_list_cardinality_fact))
  :named equation_FStar.FiniteSet.Base.set_as_list_cardinality_fact))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
; interpretation_Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(416,21-417,46); use=FStar.FiniteSet.Base.fsti(416,21-417,46)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_d323499f3ec7f3919402fd3516eca35e @x0)))
    :pattern ((ApplyTT Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043 @x0))
    :qid interpretation_Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043))
  :named interpretation_Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043))
; interpretation_Tm_abs_d323499f3ec7f3919402fd3516eca35e
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(416,21-417,46); use=FStar.FiniteSet.Base.fsti(416,21-417,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_d323499f3ec7f3919402fd3516eca35e @x1) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.nat
       (FStar.List.Tot.Base.length U_zero @x1 (FStar.FiniteSet.Base.set_as_list @x1 @x0))
       (FStar.FiniteSet.Base.cardinality @x1 @x0))))
    :pattern ((ApplyTT (Tm_abs_d323499f3ec7f3919402fd3516eca35e @x1) @x0))
    :qid interpretation_Tm_abs_d323499f3ec7f3919402fd3516eca35e))
  :named interpretation_Tm_abs_d323499f3ec7f3919402fd3516eca35e))
; kinding_Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e
;;; Fact-ids: Name FStar.FiniteSet.Base.cardinality; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e (Tm_type (U_succ U_zero)))
  :named kinding_Tm_ghost_arrow_8ba2416830b30a5598b1811669f3657e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043))
   ;; def=FStar.FiniteSet.Base.fsti(416,2-417,46); use=FStar.FiniteSet.Base.fsti(416,2-417,46)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(417,4-417,46); use=FStar.FiniteSet.Base.fsti(417,4-417,46)
      (=
       (FStar.List.Tot.Base.length U_zero @x0 (FStar.FiniteSet.Base.set_as_list @x0 @x1))
       (FStar.FiniteSet.Base.cardinality @x0 @x1)))
     :pattern
      ((FStar.List.Tot.Base.length.fuel_instrumented
        ZFuel
        U_zero
        @x0
        (FStar.FiniteSet.Base.set_as_list @x0 @x1)))
     :qid l_quant_interp_1b2e264952451468f3b4a97a12e424b5)))
  :named l_quant_interp_1b2e264952451468f3b4a97a12e424b5))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.set_as_list_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.set_as_list_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.set_as_list_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.set_as_list_cardinality_fact))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
; typing_Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043))
; typing_Tm_abs_d323499f3ec7f3919402fd3516eca35e
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(416,21-417,46); use=FStar.FiniteSet.Base.fsti(416,21-417,46)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_d323499f3ec7f3919402fd3516eca35e @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_d323499f3ec7f3919402fd3516eca35e @x0))
    :qid typing_Tm_abs_d323499f3ec7f3919402fd3516eca35e))
  :named typing_Tm_abs_d323499f3ec7f3919402fd3516eca35e))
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


(declare-fun Tm_refine_c1e5164444d04cac4eb77085ed3fd23b (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(448,2-449,53); use=FStar.FiniteSet.Base.fst(448,2-449,53)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1e5164444d04cac4eb77085ed3fd23b @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1e5164444d04cac4eb77085ed3fd23b @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1e5164444d04cac4eb77085ed3fd23b))
  :named refinement_kinding_Tm_refine_c1e5164444d04cac4eb77085ed3fd23b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(448,2-449,53); use=FStar.FiniteSet.Base.fst(448,2-449,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c1e5164444d04cac4eb77085ed3fd23b @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.FiniteSet.Base.fst(448,2-449,53); use=FStar.FiniteSet.Base.fst(448,2-449,53)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.FiniteSet.Base.set @x2))
         ;; def=FStar.FiniteSet.Base.fst(448,43-448,85); use=FStar.FiniteSet.Base.fst(448,2-449,53)
         (=
          (FStar.List.Tot.Base.length U_zero @x2 (FStar.FiniteSet.Base.set_as_list @x2 @x3))
          (FStar.FiniteSet.Base.cardinality @x2 @x3)))
        :qid refinement_interpretation_Tm_refine_c1e5164444d04cac4eb77085ed3fd23b.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c1e5164444d04cac4eb77085ed3fd23b @x2)))
    :qid refinement_interpretation_Tm_refine_c1e5164444d04cac4eb77085ed3fd23b))
  :named refinement_interpretation_Tm_refine_c1e5164444d04cac4eb77085ed3fd23b))
; haseq for Tm_refine_c1e5164444d04cac4eb77085ed3fd23b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(448,2-449,53); use=FStar.FiniteSet.Base.fst(448,2-449,53)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c1e5164444d04cac4eb77085ed3fd23b @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c1e5164444d04cac4eb77085ed3fd23b @x0))))
    :qid haseqTm_refine_c1e5164444d04cac4eb77085ed3fd23b))
  :named haseqTm_refine_c1e5164444d04cac4eb77085ed3fd23b))
; x: eqtype -> squash (forall (s: set x). FLT.length (set_as_list s) = cardinality s)
(declare-fun Tm_arrow_86d08b7361e823bcb173c157cb61ad3f () Term)
; kinding_Tm_arrow_86d08b7361e823bcb173c157cb61ad3f
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_86d08b7361e823bcb173c157cb61ad3f (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_86d08b7361e823bcb173c157cb61ad3f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(448,23-448,29); use=FStar.FiniteSet.Base.fst(448,2-449,53)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_86d08b7361e823bcb173c157cb61ad3f)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_86d08b7361e823bcb173c157cb61ad3f))
    :qid FStar.FiniteSet.Base_pre_typing_Tm_arrow_86d08b7361e823bcb173c157cb61ad3f))
  :named FStar.FiniteSet.Base_pre_typing_Tm_arrow_86d08b7361e823bcb173c157cb61ad3f))
; interpretation_Tm_arrow_86d08b7361e823bcb173c157cb61ad3f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(448,23-448,29); use=FStar.FiniteSet.Base.fst(448,2-449,53)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_86d08b7361e823bcb173c157cb61ad3f)
     (and
      ;; def=FStar.FiniteSet.Base.fst(448,23-448,29); use=FStar.FiniteSet.Base.fst(448,2-449,53)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_c1e5164444d04cac4eb77085ed3fd23b @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_86d08b7361e823bcb173c157cb61ad3f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_86d08b7361e823bcb173c157cb61ad3f))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_86d08b7361e823bcb173c157cb61ad3f))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_86d08b7361e823bcb173c157cb61ad3f))
(declare-fun Tm_refine_3743701cb2ec5bcd619c6fd7154824ae () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_3743701cb2ec5bcd619c6fd7154824ae (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_3743701cb2ec5bcd619c6fd7154824ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(448,2-449,53)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_3743701cb2ec5bcd619c6fd7154824ae)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.FiniteSet.Base.fst(448,2-449,53)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.eqtype)
         ;; def=FStar.FiniteSet.Base.fst(448,2-449,53); use=FStar.FiniteSet.Base.fst(448,2-449,53)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 (FStar.FiniteSet.Base.set @x2))
            ;; def=FStar.FiniteSet.Base.fst(448,43-448,85); use=FStar.FiniteSet.Base.fst(448,2-449,53)
            (=
             (FStar.List.Tot.Base.length U_zero @x2 (FStar.FiniteSet.Base.set_as_list @x2 @x3))
             (FStar.FiniteSet.Base.cardinality @x2 @x3)))
           :qid refinement_interpretation_Tm_refine_3743701cb2ec5bcd619c6fd7154824ae.2)))
        :qid refinement_interpretation_Tm_refine_3743701cb2ec5bcd619c6fd7154824ae.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_3743701cb2ec5bcd619c6fd7154824ae))
    :qid refinement_interpretation_Tm_refine_3743701cb2ec5bcd619c6fd7154824ae))
  :named refinement_interpretation_Tm_refine_3743701cb2ec5bcd619c6fd7154824ae))
; haseq for Tm_refine_3743701cb2ec5bcd619c6fd7154824ae
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_3743701cb2ec5bcd619c6fd7154824ae))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_3743701cb2ec5bcd619c6fd7154824ae))



; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(448,2-449,53); use=FStar.FiniteSet.Base.fst(448,2-449,53)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.FiniteSet.Base.set @x0)
       (Tm_abs_d323499f3ec7f3919402fd3516eca35e @x0)))
     ;; def=FStar.FiniteSet.Base.fst(448,2-449,53); use=FStar.FiniteSet.Base.fst(448,2-449,53)
     (forall ((@x1 Term))
      (! (implies
        (HasType @x1 (FStar.FiniteSet.Base.set @x0))
        ;; def=FStar.FiniteSet.Base.fst(448,43-448,85); use=FStar.FiniteSet.Base.fst(448,43-448,85)
        (=
         (FStar.List.Tot.Base.length U_zero @x0 (FStar.FiniteSet.Base.set_as_list @x0 @x1))
         (FStar.FiniteSet.Base.cardinality @x0 @x1)))
       :qid l_quant_interp_1618d7f959d5adc9d1dde29d2b479a76.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.FiniteSet.Base.set @x0)
        (Tm_abs_d323499f3ec7f3919402fd3516eca35e @x0))))
    :qid l_quant_interp_1618d7f959d5adc9d1dde29d2b479a76))
  :named l_quant_interp_1618d7f959d5adc9d1dde29d2b479a76))


; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.set_as_list_cardinality_fact ==> p pure_result) ==>
;     (forall (a: Prims.eqtype).
;         (* - Could not prove post-condition *)
;         forall (s: FStar.FiniteSet.Base.set a).
;           (* - Could not prove post-condition *) Prims.hasEq Prims.nat) /\
;     (forall (any_result: (_: Prims.eqtype -> Prims.prop)).
;         (fun a ->
;             forall (s: FStar.FiniteSet.Base.set a).
;               FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list s) =
;               FStar.FiniteSet.Base.cardinality s) ==
;         any_result ==>
;         (forall (a: Prims.eqtype).
;             (* - Could not prove post-condition *)
;             (forall (s: FStar.FiniteSet.Base.set a).
;                 (* - Could not prove post-condition *) Prims.hasEq Prims.nat) /\
;             (forall (any_result: (_: FStar.FiniteSet.Base.set a -> Prims.prop)).
;                 (fun s ->
;                     FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list s) =
;                     FStar.FiniteSet.Base.cardinality s) ==
;                 any_result ==>
;                 (forall (s: FStar.FiniteSet.Base.set a).
;                     (* - Could not prove post-condition *)
;                     Prims.hasEq Prims.nat /\
;                     (forall (pure_result: Prims.unit).
;                         (fun s ->
;                             FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list s)
;                             <:
;                             Prims.GTot Prims.nat) ==
;                         FStar.FiniteSet.Base.cardinality ==>
;                         FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list s) =
;                         FStar.FiniteSet.Base.cardinality s)))) /\
;         (forall (any_result:
;             (x: Prims.eqtype
;                 -> Prims.squash (forall (s: FStar.FiniteSet.Base.set x).
;                         FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list s) =
;                         FStar.FiniteSet.Base.cardinality s)))
;             (any_result:
;             Prims.squash (forall (x: Prims.eqtype) (s: FStar.FiniteSet.Base.set x).
;                   FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list s) =
;                   FStar.FiniteSet.Base.cardinality s))
;             (any_result:
;             Prims.squash (forall (x: Prims.eqtype) (s: FStar.FiniteSet.Base.set x).
;                   FStar.List.Tot.Base.length (FStar.FiniteSet.Base.set_as_list s) =
;                   FStar.FiniteSet.Base.cardinality s)).
;             p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let set_as_list_cardinality_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(448,2-449,53)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(447,8-447,38); use=FStar.FiniteSet.Base.fst(448,2-449,53)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(447,8-447,38); use=FStar.FiniteSet.Base.fst(448,2-449,53)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(447,8-447,38); use=FStar.FiniteSet.Base.fst(448,2-449,53)
                (FStar.FiniteSet.Base.set_as_list_cardinality_fact Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(448,2-449,53)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(448,2-449,53)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(448,2-449,53)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(448,2-449,53)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(448,2-449,53)
         (and
          ;; def=FStar.FiniteSet.Base.fst(448,2-449,53); use=FStar.FiniteSet.Base.fst(448,2-449,53)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.eqtype)
             ;; def=FStar.FiniteSet.Base.fst(448,2-449,53); use=FStar.FiniteSet.Base.fst(448,2-449,53)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (FStar.FiniteSet.Base.set @x2))
                ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(448,47-448,53)
                (or
                 label_3
                 ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(448,47-448,53)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(448,47-448,53)
                  (Prims.hasEq U_zero Prims.nat))))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(448,2-449,53)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
              ;; def=FStar.Classical.Sugar.fsti(107,7-107,8); use=FStar.FiniteSet.Base.fst(448,2-449,53)
              (= Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043 @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(448,2-449,53)
             (and
              ;; def=FStar.FiniteSet.Base.fst(448,2-449,53); use=FStar.FiniteSet.Base.fst(448,2-449,53)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Prims.eqtype)
                 ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(448,2-449,53)
                 (and
                  ;; def=FStar.FiniteSet.Base.fst(448,2-449,53); use=FStar.FiniteSet.Base.fst(448,2-449,53)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 (FStar.FiniteSet.Base.set @x3))
                     ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(448,47-448,53)
                     (or
                      label_4
                      ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(448,47-448,53)
                      (Valid
                       ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(448,47-448,53)
                       (Prims.hasEq U_zero Prims.nat))))
                    :qid @query.7))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(448,2-449,53)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x3))
                      ;; def=FStar.Classical.Sugar.fsti(107,7-107,8); use=FStar.FiniteSet.Base.fst(448,2-449,53)
                      (= (Tm_abs_d323499f3ec7f3919402fd3516eca35e @x3) @x4))
                     ;; def=FStar.FiniteSet.Base.fst(448,2-449,53); use=FStar.FiniteSet.Base.fst(448,2-449,53)
                     (forall ((@x5 Term))
                      (! (implies
                        (HasType @x5 (FStar.FiniteSet.Base.set @x3))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.FiniteSet.Base.fst(449,7-449,53)
                        (and
                         ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(448,47-448,53)
                         (or
                          label_5
                          ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(449,7-449,53)
                          (Valid
                           ;; def=Prims.fst(90,23-90,30); use=FStar.FiniteSet.Base.fst(449,7-449,53)
                           (Prims.hasEq U_zero Prims.nat)))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(449,7-449,20)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.unit)
                             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.FiniteSet.Base.fst(449,7-449,20)
                             (=
                              (Tm_abs_5ff6d7db9c6a891e2dcf6dae8a1c4eb7 @x3)
                              (ApplyTT FStar.FiniteSet.Base.cardinality@tok @x3)))
                            ;; def=FStar.FiniteSet.Base.fst(448,43-448,85); use=FStar.FiniteSet.Base.fst(449,7-449,53)
                            (or
                             label_6
                             ;; def=FStar.FiniteSet.Base.fst(448,43-448,85); use=FStar.FiniteSet.Base.fst(449,7-449,53)
                             (=
                              (FStar.List.Tot.Base.length
                               U_zero
                               @x3
                               (FStar.FiniteSet.Base.set_as_list @x3 @x5))
                              (FStar.FiniteSet.Base.cardinality @x3 @x5))))
                           :qid @query.10))))
                       :qid @query.9)))
                    :qid @query.8))))
                :qid @query.6))
              ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(448,2-449,53)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Tm_arrow_86d08b7361e823bcb173c157cb61ad3f)
                 ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(448,2-449,53)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 Tm_refine_3743701cb2ec5bcd619c6fd7154824ae)
                    ;; def=Prims.fst(419,66-419,102); use=FStar.FiniteSet.Base.fst(448,2-449,53)
                    (forall ((@x5 Term))
                     (! (implies
                       (HasType @x5 Tm_refine_3743701cb2ec5bcd619c6fd7154824ae)
                       ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(448,2-449,53)
                       (Valid
                        ;; def=Prims.fst(419,90-419,102); use=FStar.FiniteSet.Base.fst(448,2-449,53)
                        (ApplyTT @x1 @x5)))
                      :qid @query.13)))
                   :qid @query.12)))
                :qid @query.11))))
            :qid @query.5))))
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

; QUERY ID: (FStar.FiniteSet.Base.set_as_list_cardinality_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.all_finite_set_facts (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.difference_cardinality_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.difference_contains_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.difference_doesnt_include_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.disjoint (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.disjoint_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.empty_set_contains_no_elements_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.equal (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.equal_extensionality_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.equal_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.insert_contains_argument_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.insert_contains_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.insert_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.insert_member_cardinality_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.insert_nonmember_cardinality_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.intersect_lists (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.intersect_lists.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.intersection (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.intersection_cardinality_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.intersection_contains_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.intersection_idempotent_left_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.intersection_idempotent_right_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.length_zero_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.singleton_cardinality_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.singleton_contains_argument_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.singleton_contains_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.subset (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.subset_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.union (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.union_contains_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.union_idempotent_left_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.union_idempotent_right_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.union_lists (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.union_lists.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.union_of_disjoint_fact (Dummy_sort) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Tm_abs_0209af1c58be300a103c619a6669bbe8 () Term)
(declare-fun Tm_abs_04a78d7237469b3ebaf82f12e9536c35 (Term) Term)
(declare-fun Tm_abs_05821454cc07a24e57af36af72bac3a0 () Term)
(declare-fun Tm_abs_08bd0c776cec09af16e0aaa14997c49c (Term Term) Term)
(declare-fun Tm_abs_0f4a32ad9456ff91123b405452dfaa6a (Term Term) Term)
(declare-fun Tm_abs_113e3d8e818c62d675e1801f17dddd16 (Term Term) Term)
(declare-fun Tm_abs_11dd68a27de5bc7921b7688c62ed6181 (Term) Term)
(declare-fun Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c () Term)
(declare-fun Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 (Term Term) Term)
(declare-fun Tm_abs_1c8efbf7de1b13da0242e727bba831be () Term)
(declare-fun Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7 (Term) Term)
(declare-fun Tm_abs_1f02c590bfc80868a684ab72753df827 (Term Term) Term)
(declare-fun Tm_abs_1f3333750372e9eab192f269abe62a4f (Term Term) Term)
(declare-fun Tm_abs_2091cd7b7c77c6718795fcf336fb8285 (Term Term Term) Term)
(declare-fun Tm_abs_2226c2b9d8afa24bce571d7925345c66 () Term)
(declare-fun Tm_abs_2351f3e974c9368997c2f743f0392e92 (Term) Term)
(declare-fun Tm_abs_252b45a9bdba8de72410ffa8f147cf67 (Term) Term)
(declare-fun Tm_abs_25387e48948dfea511a0a1db4d011337 () Term)
(declare-fun Tm_abs_25c979e081dfd298722e301dba16738d (Term Term) Term)
(declare-fun Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8 (Term Term) Term)
(declare-fun Tm_abs_28d632ee464d092f39c2ba3b603a633d (Term) Term)
(declare-fun Tm_abs_2a3837894fdc8929527d9eee51fb4d65 (Term) Term)
(declare-fun Tm_abs_2b732e474d0be9bfabae7af392d527b9 () Term)
(declare-fun Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628 () Term)
(declare-fun Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c (Term Term) Term)
(declare-fun Tm_abs_2eba9615592f895aba899d2c0417a9cf (Term) Term)
(declare-fun Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4 (Term Term) Term)
(declare-fun Tm_abs_3180c18d90a3dfac8aad194c836b60f5 (Term) Term)
(declare-fun Tm_abs_35c28690bc18e850364e9a7409b15ae0 () Term)
(declare-fun Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead () Term)
(declare-fun Tm_abs_3e350befd8a9204a46e0b07217193a66 (Term Term Term) Term)
(declare-fun Tm_abs_44ceaa160d9591ed9fab79772911965c (Term) Term)
(declare-fun Tm_abs_47f4ce4b5019ee96e996c0ed566a1065 (Term Term Term) Term)
(declare-fun Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4 (Term Term) Term)
(declare-fun Tm_abs_492f7f3e9210eaed43e5849e99b40522 (Term) Term)
(declare-fun Tm_abs_4b9cb388d2197913b463b889e06d4be8 () Term)
(declare-fun Tm_abs_4d93c5440f8fcd2ec38993132df44093 (Term) Term)
(declare-fun Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe (Term) Term)
(declare-fun Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308 (Term Term) Term)
(declare-fun Tm_abs_5d1cefd81357a483d4f58c635b575d75 (Term) Term)
(declare-fun Tm_abs_614899ea70c63f281968c3ef3775e082 () Term)
(declare-fun Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9 (Term Term) Term)
(declare-fun Tm_abs_63708d3e9c8c32873decf0d19ed60fa0 (Term) Term)
(declare-fun Tm_abs_6a8a5bdc854457badf1a968c870b7442 () Term)
(declare-fun Tm_abs_6af39219f8d68f92df1c9e7bdfadadef (Term) Term)
(declare-fun Tm_abs_6cb311574e99d6639e3074dc0669842a (Term Term Term) Term)
(declare-fun Tm_abs_6e21d3d883ff5cb65a4413ea26374f45 (Term) Term)
(declare-fun Tm_abs_70eb6ffd8ecde383b5510ac772258112 (Term Term) Term)
(declare-fun Tm_abs_7496333d6afa32ad453db7953de61374 (Term Term Term) Term)
(declare-fun Tm_abs_75e468fe3e835ccbd205b7b44045c8fd () Term)
(declare-fun Tm_abs_7be25cd77e2f5cc119425762c06df74e (Term Term) Term)
(declare-fun Tm_abs_8c4f78e2e8773710c8a7500879581899 (Term Term Term) Term)
(declare-fun Tm_abs_925234d6412dafee6bac6b280228a3ed (Term) Term)
(declare-fun Tm_abs_956e72d74d1562cfe92f3dedd54f3369 (Term) Term)
(declare-fun Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b (Term) Term)
(declare-fun Tm_abs_981f9144dcd6c008c34607b9bc2180f1 (Term Term Term) Term)
(declare-fun Tm_abs_9854602d628163e48fe0132ebebd2d4c (Term Term) Term)
(declare-fun Tm_abs_98e2961b35625abb3a0e9132b1ce5db1 () Term)
(declare-fun Tm_abs_995c6ef40612f845137b6adef9a5d429 (Term) Term)
(declare-fun Tm_abs_9a9925111eded2d594b8061e052188a0 () Term)
(declare-fun Tm_abs_9e103e1a1c7618d97cea7622fc181e64 () Term)
(declare-fun Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe (Term Term Term) Term)
(declare-fun Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff () Term)
(declare-fun Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d (Term) Term)
(declare-fun Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da (Term Term Term) Term)
(declare-fun Tm_abs_a81688f3fa539788bea288c8cfb70a6c () Term)
(declare-fun Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a () Term)
(declare-fun Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d (Term) Term)
(declare-fun Tm_abs_ac13d37da711d6da5ba7669a11ea83dd (Term Term) Term)
(declare-fun Tm_abs_b0c50d6719d1f2428a13f588d8825914 () Term)
(declare-fun Tm_abs_b2acadf15e36de7a6e3ca1b473b193da () Term)
(declare-fun Tm_abs_b3c9e14ff62725efe199e615b44267f0 (Term Term) Term)
(declare-fun Tm_abs_b45ffaf1b801778ac8f53ce7949034e8 (Term) Term)
(declare-fun Tm_abs_bc90518925c9dc636386b241e3b3ad55 (Term Term) Term)
(declare-fun Tm_abs_bca7de96708039b8a36669da00e715a3 (Term Term) Term)
(declare-fun Tm_abs_bfa363e59321f21d41fe1018f997d2fa (Term Term) Term)
(declare-fun Tm_abs_c1e49b27ff3fac15895ae558ebb724f6 () Term)
(declare-fun Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa (Term Term) Term)
(declare-fun Tm_abs_c73611edb3be9bd898a0acfddae4ef35 () Term)
(declare-fun Tm_abs_c9780d93eeaff81cc902531fa39f68eb (Term Term) Term)
(declare-fun Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e (Term Term Term) Term)
(declare-fun Tm_abs_cba5802f7f515da5b03a10290687995d (Term Term Term) Term)
(declare-fun Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20 (Term Term) Term)
(declare-fun Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9 () Term)
(declare-fun Tm_abs_de1f265863e6aef7d88920e02c8dc9cf (Term) Term)
(declare-fun Tm_abs_ded3021ca860463767f9f68f262fc957 () Term)
(declare-fun Tm_abs_dfe8b8c48241b7263d783a66f2a86511 (Term) Term)
(declare-fun Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 (Term Term Term) Term)
(declare-fun Tm_abs_eb3abe62f6106a97cb693a786161b424 (Term Term Term) Term)
(declare-fun Tm_abs_eb9aafd346f16f454cb3b34b3d3b71ad (Term Term Term) Term)
(declare-fun Tm_abs_ec817f8cd782aa7907e72141ae619a8d (Term) Term)
(declare-fun Tm_abs_f2860f7cc02f9ba5be13a45e098182d1 (Term Term Term) Term)
(declare-fun Tm_abs_f4379628b4e198c8b212959e7974b1e7 () Term)
(declare-fun Tm_refine_4f66bcd1a830e3bf9add569516731d3d (Term Term Term) Term)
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
; Equation for FStar.FiniteSet.Base.all_finite_set_facts
;;; Fact-ids: Name FStar.FiniteSet.Base.all_finite_set_facts; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
     (FStar.FiniteSet.Base.all_finite_set_facts @u0)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (Prims.l_and
         (Prims.l_and
          (Prims.l_and
           (Prims.l_and
            (Prims.l_and
             (Prims.l_and
              (Prims.l_and
               (Prims.l_and
                (Prims.l_and
                 (Prims.l_and
                  (Prims.l_and
                   (Prims.l_and
                    (Prims.l_and
                     (Prims.l_and
                      (Prims.l_and
                       (Prims.l_and
                        (Prims.l_and
                         (Prims.l_and
                          (Prims.l_and
                           (Prims.l_and
                            (Prims.l_and
                             (Prims.l_and
                              (Prims.l_and
                               (Prims.l_and
                                (Prims.l_and
                                 (Prims.l_and
                                  (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact
                                   Dummy_value)
                                  (FStar.FiniteSet.Base.length_zero_fact Dummy_value))
                                 (FStar.FiniteSet.Base.singleton_contains_argument_fact Dummy_value))
                                (FStar.FiniteSet.Base.singleton_contains_fact Dummy_value))
                               (FStar.FiniteSet.Base.singleton_cardinality_fact Dummy_value))
                              (FStar.FiniteSet.Base.insert_fact Dummy_value))
                             (FStar.FiniteSet.Base.insert_contains_argument_fact Dummy_value))
                            (FStar.FiniteSet.Base.insert_contains_fact Dummy_value))
                           (FStar.FiniteSet.Base.insert_member_cardinality_fact Dummy_value))
                          (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact Dummy_value))
                         (FStar.FiniteSet.Base.union_contains_fact Dummy_value))
                        (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact
                         Dummy_value))
                       (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact
                        Dummy_value))
                      (FStar.FiniteSet.Base.union_of_disjoint_fact Dummy_value))
                     (FStar.FiniteSet.Base.intersection_contains_fact Dummy_value))
                    (FStar.FiniteSet.Base.union_idempotent_right_fact Dummy_value))
                   (FStar.FiniteSet.Base.union_idempotent_left_fact Dummy_value))
                  (FStar.FiniteSet.Base.intersection_idempotent_right_fact Dummy_value))
                 (FStar.FiniteSet.Base.intersection_idempotent_left_fact Dummy_value))
                (FStar.FiniteSet.Base.intersection_cardinality_fact Dummy_value))
               (FStar.FiniteSet.Base.difference_contains_fact Dummy_value))
              (FStar.FiniteSet.Base.difference_doesnt_include_fact Dummy_value))
             (FStar.FiniteSet.Base.difference_cardinality_fact Dummy_value))
            (FStar.FiniteSet.Base.subset_fact Dummy_value))
           (FStar.FiniteSet.Base.equal_fact Dummy_value))
          (FStar.FiniteSet.Base.equal_extensionality_fact Dummy_value))
         (FStar.FiniteSet.Base.disjoint_fact Dummy_value))
        (FStar.FiniteSet.Base.insert_remove_fact Dummy_value))
       (FStar.FiniteSet.Base.remove_insert_fact Dummy_value))
      (FStar.FiniteSet.Base.set_as_list_cardinality_fact Dummy_value)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
      (FStar.FiniteSet.Base.all_finite_set_facts @u0))
    :qid defn_equation_FStar.FiniteSet.Base.all_finite_set_facts))
  :named defn_equation_FStar.FiniteSet.Base.all_finite_set_facts))
; Equation for FStar.FiniteSet.Base.difference_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
     (FStar.FiniteSet.Base.difference_cardinality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_9a9925111eded2d594b8061e052188a0))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
      (FStar.FiniteSet.Base.difference_cardinality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.difference_cardinality_fact))
  :named defn_equation_FStar.FiniteSet.Base.difference_cardinality_fact))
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
; Equation for FStar.FiniteSet.Base.disjoint_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
     (FStar.FiniteSet.Base.disjoint_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_b0c50d6719d1f2428a13f588d8825914))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
      (FStar.FiniteSet.Base.disjoint_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.disjoint_fact))
  :named defn_equation_FStar.FiniteSet.Base.disjoint_fact))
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
; Equation for FStar.FiniteSet.Base.equal_extensionality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
     (FStar.FiniteSet.Base.equal_extensionality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_a81688f3fa539788bea288c8cfb70a6c))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
      (FStar.FiniteSet.Base.equal_extensionality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.equal_extensionality_fact))
  :named defn_equation_FStar.FiniteSet.Base.equal_extensionality_fact))
; Equation for FStar.FiniteSet.Base.equal_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
     (FStar.FiniteSet.Base.equal_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_2b732e474d0be9bfabae7af392d527b9))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
      (FStar.FiniteSet.Base.equal_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.equal_fact))
  :named defn_equation_FStar.FiniteSet.Base.equal_fact))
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
; Equation for FStar.FiniteSet.Base.subset
;;; Fact-ids: Name FStar.FiniteSet.Base.subset; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(137,4-137,10); use=FStar.FiniteSet.Base.fst(137,4-137,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.subset @x0 @x1 @x2)
     (Prims.l_Forall U_zero @x0 (Tm_abs_47f4ce4b5019ee96e996c0ed566a1065 @x0 @x1 @x2)))
    :pattern ((FStar.FiniteSet.Base.subset @x0 @x1 @x2))
    :qid defn_equation_FStar.FiniteSet.Base.subset))
  :named defn_equation_FStar.FiniteSet.Base.subset))
; Equation for FStar.FiniteSet.Base.subset_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
     (FStar.FiniteSet.Base.subset_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_6a8a5bdc854457badf1a968c870b7442))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
      (FStar.FiniteSet.Base.subset_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.subset_fact))
  :named defn_equation_FStar.FiniteSet.Base.subset_fact))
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
; Equation for FStar.FiniteSet.Base.all_finite_set_facts
;;; Fact-ids: Name FStar.FiniteSet.Base.all_finite_set_facts; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
      (FStar.FiniteSet.Base.all_finite_set_facts @u0))
     ;; def=FStar.FiniteSet.Base.fsti(425,4-454,33); use=FStar.FiniteSet.Base.fsti(425,4-454,33)
     (and
      ;; def=FStar.FiniteSet.Base.fsti(425,4-425,39); use=FStar.FiniteSet.Base.fsti(425,4-425,39)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(425,4-425,39); use=FStar.FiniteSet.Base.fsti(425,4-425,39)
       (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(426,5-426,21); use=FStar.FiniteSet.Base.fsti(426,5-426,21)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(426,5-426,21); use=FStar.FiniteSet.Base.fsti(426,5-426,21)
       (FStar.FiniteSet.Base.length_zero_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(427,5-427,37); use=FStar.FiniteSet.Base.fsti(427,5-427,37)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(427,5-427,37); use=FStar.FiniteSet.Base.fsti(427,5-427,37)
       (FStar.FiniteSet.Base.singleton_contains_argument_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(428,5-428,28); use=FStar.FiniteSet.Base.fsti(428,5-428,28)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(428,5-428,28); use=FStar.FiniteSet.Base.fsti(428,5-428,28)
       (FStar.FiniteSet.Base.singleton_contains_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(429,5-429,31); use=FStar.FiniteSet.Base.fsti(429,5-429,31)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(429,5-429,31); use=FStar.FiniteSet.Base.fsti(429,5-429,31)
       (FStar.FiniteSet.Base.singleton_cardinality_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(430,5-430,16); use=FStar.FiniteSet.Base.fsti(430,5-430,16)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(430,5-430,16); use=FStar.FiniteSet.Base.fsti(430,5-430,16)
       (FStar.FiniteSet.Base.insert_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(431,5-431,34); use=FStar.FiniteSet.Base.fsti(431,5-431,34)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(431,5-431,34); use=FStar.FiniteSet.Base.fsti(431,5-431,34)
       (FStar.FiniteSet.Base.insert_contains_argument_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(432,5-432,25); use=FStar.FiniteSet.Base.fsti(432,5-432,25)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(432,5-432,25); use=FStar.FiniteSet.Base.fsti(432,5-432,25)
       (FStar.FiniteSet.Base.insert_contains_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(433,5-433,35); use=FStar.FiniteSet.Base.fsti(433,5-433,35)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(433,5-433,35); use=FStar.FiniteSet.Base.fsti(433,5-433,35)
       (FStar.FiniteSet.Base.insert_member_cardinality_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(434,5-434,38); use=FStar.FiniteSet.Base.fsti(434,5-434,38)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(434,5-434,38); use=FStar.FiniteSet.Base.fsti(434,5-434,38)
       (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(435,5-435,24); use=FStar.FiniteSet.Base.fsti(435,5-435,24)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(435,5-435,24); use=FStar.FiniteSet.Base.fsti(435,5-435,24)
       (FStar.FiniteSet.Base.union_contains_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(436,5-436,52); use=FStar.FiniteSet.Base.fsti(436,5-436,52)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(436,5-436,52); use=FStar.FiniteSet.Base.fsti(436,5-436,52)
       (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(437,5-437,53); use=FStar.FiniteSet.Base.fsti(437,5-437,53)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(437,5-437,53); use=FStar.FiniteSet.Base.fsti(437,5-437,53)
       (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(438,5-438,27); use=FStar.FiniteSet.Base.fsti(438,5-438,27)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(438,5-438,27); use=FStar.FiniteSet.Base.fsti(438,5-438,27)
       (FStar.FiniteSet.Base.union_of_disjoint_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(439,5-439,31); use=FStar.FiniteSet.Base.fsti(439,5-439,31)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(439,5-439,31); use=FStar.FiniteSet.Base.fsti(439,5-439,31)
       (FStar.FiniteSet.Base.intersection_contains_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(440,5-440,32); use=FStar.FiniteSet.Base.fsti(440,5-440,32)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(440,5-440,32); use=FStar.FiniteSet.Base.fsti(440,5-440,32)
       (FStar.FiniteSet.Base.union_idempotent_right_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(441,5-441,31); use=FStar.FiniteSet.Base.fsti(441,5-441,31)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(441,5-441,31); use=FStar.FiniteSet.Base.fsti(441,5-441,31)
       (FStar.FiniteSet.Base.union_idempotent_left_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(442,5-442,39); use=FStar.FiniteSet.Base.fsti(442,5-442,39)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(442,5-442,39); use=FStar.FiniteSet.Base.fsti(442,5-442,39)
       (FStar.FiniteSet.Base.intersection_idempotent_right_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(443,5-443,38); use=FStar.FiniteSet.Base.fsti(443,5-443,38)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(443,5-443,38); use=FStar.FiniteSet.Base.fsti(443,5-443,38)
       (FStar.FiniteSet.Base.intersection_idempotent_left_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(444,5-444,34); use=FStar.FiniteSet.Base.fsti(444,5-444,34)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(444,5-444,34); use=FStar.FiniteSet.Base.fsti(444,5-444,34)
       (FStar.FiniteSet.Base.intersection_cardinality_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(445,5-445,29); use=FStar.FiniteSet.Base.fsti(445,5-445,29)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(445,5-445,29); use=FStar.FiniteSet.Base.fsti(445,5-445,29)
       (FStar.FiniteSet.Base.difference_contains_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(446,5-446,35); use=FStar.FiniteSet.Base.fsti(446,5-446,35)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(446,5-446,35); use=FStar.FiniteSet.Base.fsti(446,5-446,35)
       (FStar.FiniteSet.Base.difference_doesnt_include_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(447,5-447,32); use=FStar.FiniteSet.Base.fsti(447,5-447,32)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(447,5-447,32); use=FStar.FiniteSet.Base.fsti(447,5-447,32)
       (FStar.FiniteSet.Base.difference_cardinality_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(448,5-448,16); use=FStar.FiniteSet.Base.fsti(448,5-448,16)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(448,5-448,16); use=FStar.FiniteSet.Base.fsti(448,5-448,16)
       (FStar.FiniteSet.Base.subset_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(449,5-449,15); use=FStar.FiniteSet.Base.fsti(449,5-449,15)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(449,5-449,15); use=FStar.FiniteSet.Base.fsti(449,5-449,15)
       (FStar.FiniteSet.Base.equal_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(450,5-450,30); use=FStar.FiniteSet.Base.fsti(450,5-450,30)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(450,5-450,30); use=FStar.FiniteSet.Base.fsti(450,5-450,30)
       (FStar.FiniteSet.Base.equal_extensionality_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(451,5-451,18); use=FStar.FiniteSet.Base.fsti(451,5-451,18)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(451,5-451,18); use=FStar.FiniteSet.Base.fsti(451,5-451,18)
       (FStar.FiniteSet.Base.disjoint_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(452,5-452,23); use=FStar.FiniteSet.Base.fsti(452,5-452,23)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(452,5-452,23); use=FStar.FiniteSet.Base.fsti(452,5-452,23)
       (FStar.FiniteSet.Base.insert_remove_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(453,5-453,23); use=FStar.FiniteSet.Base.fsti(453,5-453,23)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(453,5-453,23); use=FStar.FiniteSet.Base.fsti(453,5-453,23)
       (FStar.FiniteSet.Base.remove_insert_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(454,5-454,33); use=FStar.FiniteSet.Base.fsti(454,5-454,33)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(454,5-454,33); use=FStar.FiniteSet.Base.fsti(454,5-454,33)
       (FStar.FiniteSet.Base.set_as_list_cardinality_fact Dummy_value))))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
      (FStar.FiniteSet.Base.all_finite_set_facts @u0))
    :qid equation_FStar.FiniteSet.Base.all_finite_set_facts))
  :named equation_FStar.FiniteSet.Base.all_finite_set_facts))
; Equation for FStar.FiniteSet.Base.difference_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
      (FStar.FiniteSet.Base.difference_cardinality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(365,2-367,89); use=FStar.FiniteSet.Base.fsti(365,2-367,89)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(366,6-367,89); use=FStar.FiniteSet.Base.fsti(366,6-367,89)
        (and
         ;; def=FStar.FiniteSet.Base.fsti(366,6-366,132); use=FStar.FiniteSet.Base.fsti(366,6-366,132)
         (=
          (Prims.op_Addition
           (Prims.op_Addition
            (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x2 @x3))
            (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x3 @x2)))
           (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
          (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
         ;; def=FStar.FiniteSet.Base.fsti(367,7-367,89); use=FStar.FiniteSet.Base.fsti(367,7-367,89)
         (=
          (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x2 @x3))
          (Prims.op_Subtraction
           (FStar.FiniteSet.Base.cardinality @x1 @x2)
           (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3))))))
       :pattern
        ((FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.difference_cardinality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
      (FStar.FiniteSet.Base.difference_cardinality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.difference_cardinality_fact))
  :named equation_FStar.FiniteSet.Base.difference_cardinality_fact))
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
; Equation for FStar.FiniteSet.Base.disjoint_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
      (FStar.FiniteSet.Base.disjoint_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(402,2-403,99); use=FStar.FiniteSet.Base.fsti(402,2-403,99)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(403,4-403,99); use=FStar.FiniteSet.Base.fsti(403,4-403,99)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(403,4-403,18); use=FStar.FiniteSet.Base.fsti(403,4-403,18)
         (Valid
          ;; def=FStar.FiniteSet.Base.fsti(403,4-403,18); use=FStar.FiniteSet.Base.fsti(403,4-403,18)
          (FStar.FiniteSet.Base.disjoint @x1 @x2 @x3))
         ;; def=FStar.FiniteSet.Base.fsti(403,24-403,99); use=FStar.FiniteSet.Base.fsti(403,24-403,99)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 @x1)
            ;; def=FStar.FiniteSet.Base.fsti(403,66-403,98); use=FStar.FiniteSet.Base.fsti(403,66-403,98)
            (or
             (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2)))
             (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3)))))
           :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 @x2))
           :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 @x3))
           :qid equation_FStar.FiniteSet.Base.disjoint_fact.2))))
       :pattern ((FStar.FiniteSet.Base.disjoint @x1 @x2 @x3))
       :qid equation_FStar.FiniteSet.Base.disjoint_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
      (FStar.FiniteSet.Base.disjoint_fact @u0))
    :qid equation_FStar.FiniteSet.Base.disjoint_fact))
  :named equation_FStar.FiniteSet.Base.disjoint_fact))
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
; Equation for FStar.FiniteSet.Base.equal
;;; Fact-ids: Name FStar.FiniteSet.Base.equal; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(144,4-144,9); use=FStar.FiniteSet.Base.fst(144,4-144,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.equal @x0 @x1 @x2)
     (FStar.FunctionalExtensionality.feq
      U_zero
      U_zero
      @x0
      (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
      @x1
      @x2))
    :pattern ((FStar.FiniteSet.Base.equal @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.equal))
  :named equation_FStar.FiniteSet.Base.equal))
; Equation for FStar.FiniteSet.Base.equal_extensionality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
      (FStar.FiniteSet.Base.equal_extensionality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(393,2-394,28); use=FStar.FiniteSet.Base.fsti(393,2-394,28)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         ;; def=FStar.FiniteSet.Base.fsti(394,4-394,15); use=FStar.FiniteSet.Base.fsti(394,4-394,15)
         (Valid
          ;; def=FStar.FiniteSet.Base.fsti(394,4-394,15); use=FStar.FiniteSet.Base.fsti(394,4-394,15)
          (FStar.FiniteSet.Base.equal @x1 @x2 @x3)))
        ;; def=FStar.FiniteSet.Base.fsti(394,20-394,28); use=FStar.FiniteSet.Base.fsti(394,20-394,28)
        (= @x2 @x3))
       :pattern ((FStar.FiniteSet.Base.equal @x1 @x2 @x3))
       :qid equation_FStar.FiniteSet.Base.equal_extensionality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
      (FStar.FiniteSet.Base.equal_extensionality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.equal_extensionality_fact))
  :named equation_FStar.FiniteSet.Base.equal_extensionality_fact))
; Equation for FStar.FiniteSet.Base.equal_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
      (FStar.FiniteSet.Base.equal_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(384,2-385,86); use=FStar.FiniteSet.Base.fsti(384,2-385,86)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(385,4-385,86); use=FStar.FiniteSet.Base.fsti(385,4-385,86)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(385,4-385,15); use=FStar.FiniteSet.Base.fsti(385,4-385,15)
         (Valid
          ;; def=FStar.FiniteSet.Base.fsti(385,4-385,15); use=FStar.FiniteSet.Base.fsti(385,4-385,15)
          (FStar.FiniteSet.Base.equal @x1 @x2 @x3))
         ;; def=FStar.FiniteSet.Base.fsti(385,21-385,86); use=FStar.FiniteSet.Base.fsti(385,21-385,86)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 @x1)
            ;; def=FStar.FiniteSet.Base.fsti(385,63-385,85); use=FStar.FiniteSet.Base.fsti(385,63-385,85)
            (iff
             ;; def=FStar.FiniteSet.Base.fsti(385,63-385,71); use=FStar.FiniteSet.Base.fsti(385,63-385,71)
             (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2))
             ;; def=FStar.FiniteSet.Base.fsti(385,77-385,85); use=FStar.FiniteSet.Base.fsti(385,77-385,85)
             (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3))))
           :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 @x2))
           :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 @x3))
           :qid equation_FStar.FiniteSet.Base.equal_fact.2))))
       :pattern ((FStar.FiniteSet.Base.equal @x1 @x2 @x3))
       :qid equation_FStar.FiniteSet.Base.equal_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
      (FStar.FiniteSet.Base.equal_fact @u0))
    :qid equation_FStar.FiniteSet.Base.equal_fact))
  :named equation_FStar.FiniteSet.Base.equal_fact))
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
; Equation for FStar.FiniteSet.Base.subset
;;; Fact-ids: Name FStar.FiniteSet.Base.subset; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(137,4-137,10); use=FStar.FiniteSet.Base.fst(137,4-137,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.FiniteSet.Base.subset @x0 @x1 @x2))
     ;; def=FStar.FiniteSet.Base.fst(138,2-138,43); use=FStar.FiniteSet.Base.fst(138,2-138,43)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 @x0)
         ;; def=FStar.FiniteSet.Base.fst(138,12-138,25); use=FStar.FiniteSet.Base.fst(138,12-138,25)
         (= (ApplyTT @x1 @x3) (BoxBool true)))
        ;; def=FStar.FiniteSet.Base.fst(138,30-138,43); use=FStar.FiniteSet.Base.fst(138,30-138,43)
        (= (ApplyTT @x2 @x3) (BoxBool true)))
       :qid equation_FStar.FiniteSet.Base.subset.1)))
    :pattern ((FStar.FiniteSet.Base.subset @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.subset))
  :named equation_FStar.FiniteSet.Base.subset))
; Equation for FStar.FiniteSet.Base.subset_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
      (FStar.FiniteSet.Base.subset_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(375,2-376,86); use=FStar.FiniteSet.Base.fsti(375,2-376,86)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(376,4-376,86); use=FStar.FiniteSet.Base.fsti(376,4-376,86)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(376,4-376,16); use=FStar.FiniteSet.Base.fsti(376,4-376,16)
         (Valid
          ;; def=FStar.FiniteSet.Base.fsti(376,4-376,16); use=FStar.FiniteSet.Base.fsti(376,4-376,16)
          (FStar.FiniteSet.Base.subset @x1 @x2 @x3))
         ;; def=FStar.FiniteSet.Base.fsti(376,22-376,86); use=FStar.FiniteSet.Base.fsti(376,22-376,86)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 @x1)
             ;; def=FStar.FiniteSet.Base.fsti(376,64-376,72); use=FStar.FiniteSet.Base.fsti(376,64-376,72)
             (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2)))
            ;; def=FStar.FiniteSet.Base.fsti(376,77-376,85); use=FStar.FiniteSet.Base.fsti(376,77-376,85)
            (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3)))
           :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 @x2))
           :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 @x3))
           :qid equation_FStar.FiniteSet.Base.subset_fact.2))))
       :pattern ((FStar.FiniteSet.Base.subset @x1 @x2 @x3))
       :qid equation_FStar.FiniteSet.Base.subset_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
      (FStar.FiniteSet.Base.subset_fact @u0))
    :qid equation_FStar.FiniteSet.Base.subset_fact))
  :named equation_FStar.FiniteSet.Base.subset_fact))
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
; Equation for Prims.l_iff
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.l_iff @x0 @x1) (Prims.l_and (Prims.l_imp @x0 @x1) (Prims.l_imp @x1 @x0)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid equation_Prims.l_iff))
  :named equation_Prims.l_iff))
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
; interpretation_Tm_abs_04a78d7237469b3ebaf82f12e9536c35
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(365,33-367,89); use=FStar.FiniteSet.Base.fsti(365,33-367,89)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_04a78d7237469b3ebaf82f12e9536c35 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_b3c9e14ff62725efe199e615b44267f0 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_04a78d7237469b3ebaf82f12e9536c35 @x1) @x0))
    :qid interpretation_Tm_abs_04a78d7237469b3ebaf82f12e9536c35))
  :named interpretation_Tm_abs_04a78d7237469b3ebaf82f12e9536c35))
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
; interpretation_Tm_abs_113e3d8e818c62d675e1801f17dddd16
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(375,33-376,86); use=FStar.FiniteSet.Base.fsti(375,33-376,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_113e3d8e818c62d675e1801f17dddd16 @x1 @x2) @x0)
     (Prims.l_iff
      (FStar.FiniteSet.Base.subset @x1 @x2 @x0)
      (Prims.l_Forall U_zero @x1 (Tm_abs_6cb311574e99d6639e3074dc0669842a @x1 @x2 @x0))))
    :pattern ((ApplyTT (Tm_abs_113e3d8e818c62d675e1801f17dddd16 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_113e3d8e818c62d675e1801f17dddd16))
  :named interpretation_Tm_abs_113e3d8e818c62d675e1801f17dddd16))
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
; interpretation_Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(384,33-385,86); use=FStar.FiniteSet.Base.fsti(384,33-385,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_ac13d37da711d6da5ba7669a11ea83dd @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7 @x1) @x0))
    :qid interpretation_Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7))
  :named interpretation_Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7))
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
; interpretation_Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(402,33-403,99); use=FStar.FiniteSet.Base.fsti(402,33-403,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8 @x1 @x2) @x0)
     (Prims.l_iff
      (FStar.FiniteSet.Base.disjoint @x1 @x2 @x0)
      (Prims.l_Forall U_zero @x1 (Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x1 @x2 @x0))))
    :pattern ((ApplyTT (Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8))
  :named interpretation_Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8))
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
; interpretation_Tm_abs_2b732e474d0be9bfabae7af392d527b9
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(384,21-385,86); use=FStar.FiniteSet.Base.fsti(384,21-385,86)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_2b732e474d0be9bfabae7af392d527b9 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7 @x0)))
    :pattern ((ApplyTT Tm_abs_2b732e474d0be9bfabae7af392d527b9 @x0))
    :qid interpretation_Tm_abs_2b732e474d0be9bfabae7af392d527b9))
  :named interpretation_Tm_abs_2b732e474d0be9bfabae7af392d527b9))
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
; interpretation_Tm_abs_3180c18d90a3dfac8aad194c836b60f5
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(375,33-376,86); use=FStar.FiniteSet.Base.fsti(375,33-376,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_3180c18d90a3dfac8aad194c836b60f5 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_113e3d8e818c62d675e1801f17dddd16 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_3180c18d90a3dfac8aad194c836b60f5 @x1) @x0))
    :qid interpretation_Tm_abs_3180c18d90a3dfac8aad194c836b60f5))
  :named interpretation_Tm_abs_3180c18d90a3dfac8aad194c836b60f5))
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
; interpretation_Tm_abs_47f4ce4b5019ee96e996c0ed566a1065
;;; Fact-ids: Name FStar.FiniteSet.Base.subset; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(138,2-138,43); use=FStar.FiniteSet.Base.fst(138,2-138,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_47f4ce4b5019ee96e996c0ed566a1065 @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_Equality Prims.bool (ApplyTT @x2 @x0) (BoxBool true)))
      (Prims.b2t (Prims.op_Equality Prims.bool (ApplyTT @x3 @x0) (BoxBool true)))))
    :pattern ((ApplyTT (Tm_abs_47f4ce4b5019ee96e996c0ed566a1065 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_47f4ce4b5019ee96e996c0ed566a1065))
  :named interpretation_Tm_abs_47f4ce4b5019ee96e996c0ed566a1065))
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
; interpretation_Tm_abs_5d1cefd81357a483d4f58c635b575d75
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(393,33-394,28); use=FStar.FiniteSet.Base.fsti(393,33-394,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_5d1cefd81357a483d4f58c635b575d75 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_bca7de96708039b8a36669da00e715a3 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_5d1cefd81357a483d4f58c635b575d75 @x1) @x0))
    :qid interpretation_Tm_abs_5d1cefd81357a483d4f58c635b575d75))
  :named interpretation_Tm_abs_5d1cefd81357a483d4f58c635b575d75))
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
; interpretation_Tm_abs_6a8a5bdc854457badf1a968c870b7442
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(375,21-376,86); use=FStar.FiniteSet.Base.fsti(375,21-376,86)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_6a8a5bdc854457badf1a968c870b7442 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_3180c18d90a3dfac8aad194c836b60f5 @x0)))
    :pattern ((ApplyTT Tm_abs_6a8a5bdc854457badf1a968c870b7442 @x0))
    :qid interpretation_Tm_abs_6a8a5bdc854457badf1a968c870b7442))
  :named interpretation_Tm_abs_6a8a5bdc854457badf1a968c870b7442))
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
; interpretation_Tm_abs_6cb311574e99d6639e3074dc0669842a
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(376,22-376,86); use=FStar.FiniteSet.Base.fsti(376,22-376,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6cb311574e99d6639e3074dc0669842a @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x3))))
    :pattern ((ApplyTT (Tm_abs_6cb311574e99d6639e3074dc0669842a @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6cb311574e99d6639e3074dc0669842a))
  :named interpretation_Tm_abs_6cb311574e99d6639e3074dc0669842a))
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
; interpretation_Tm_abs_7496333d6afa32ad453db7953de61374
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(385,21-385,86); use=FStar.FiniteSet.Base.fsti(385,21-385,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_7496333d6afa32ad453db7953de61374 @x1 @x2 @x3) @x0)
     (Prims.l_iff
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x3))))
    :pattern ((ApplyTT (Tm_abs_7496333d6afa32ad453db7953de61374 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_7496333d6afa32ad453db7953de61374))
  :named interpretation_Tm_abs_7496333d6afa32ad453db7953de61374))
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
; interpretation_Tm_abs_9a9925111eded2d594b8061e052188a0
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(365,21-367,89); use=FStar.FiniteSet.Base.fsti(365,21-367,89)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_9a9925111eded2d594b8061e052188a0 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_04a78d7237469b3ebaf82f12e9536c35 @x0)))
    :pattern ((ApplyTT Tm_abs_9a9925111eded2d594b8061e052188a0 @x0))
    :qid interpretation_Tm_abs_9a9925111eded2d594b8061e052188a0))
  :named interpretation_Tm_abs_9a9925111eded2d594b8061e052188a0))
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
; interpretation_Tm_abs_a81688f3fa539788bea288c8cfb70a6c
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(393,21-394,28); use=FStar.FiniteSet.Base.fsti(393,21-394,28)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_a81688f3fa539788bea288c8cfb70a6c @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_5d1cefd81357a483d4f58c635b575d75 @x0)))
    :pattern ((ApplyTT Tm_abs_a81688f3fa539788bea288c8cfb70a6c @x0))
    :qid interpretation_Tm_abs_a81688f3fa539788bea288c8cfb70a6c))
  :named interpretation_Tm_abs_a81688f3fa539788bea288c8cfb70a6c))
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
; interpretation_Tm_abs_ac13d37da711d6da5ba7669a11ea83dd
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(384,33-385,86); use=FStar.FiniteSet.Base.fsti(384,33-385,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_ac13d37da711d6da5ba7669a11ea83dd @x1 @x2) @x0)
     (Prims.l_iff
      (FStar.FiniteSet.Base.equal @x1 @x2 @x0)
      (Prims.l_Forall U_zero @x1 (Tm_abs_7496333d6afa32ad453db7953de61374 @x1 @x2 @x0))))
    :pattern ((ApplyTT (Tm_abs_ac13d37da711d6da5ba7669a11ea83dd @x1 @x2) @x0))
    :qid interpretation_Tm_abs_ac13d37da711d6da5ba7669a11ea83dd))
  :named interpretation_Tm_abs_ac13d37da711d6da5ba7669a11ea83dd))
; interpretation_Tm_abs_b0c50d6719d1f2428a13f588d8825914
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(402,21-403,99); use=FStar.FiniteSet.Base.fsti(402,21-403,99)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_b0c50d6719d1f2428a13f588d8825914 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_ec817f8cd782aa7907e72141ae619a8d @x0)))
    :pattern ((ApplyTT Tm_abs_b0c50d6719d1f2428a13f588d8825914 @x0))
    :qid interpretation_Tm_abs_b0c50d6719d1f2428a13f588d8825914))
  :named interpretation_Tm_abs_b0c50d6719d1f2428a13f588d8825914))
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
; interpretation_Tm_abs_b3c9e14ff62725efe199e615b44267f0
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(365,33-367,89); use=FStar.FiniteSet.Base.fsti(365,33-367,89)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_b3c9e14ff62725efe199e615b44267f0 @x1 @x2) @x0)
     (Prims.l_and
      (Prims.b2t
       (Prims.op_Equality
        Prims.int
        (Prims.op_Addition
         (Prims.op_Addition
          (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x2 @x0))
          (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x0 @x2)))
         (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x0)))
        (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x0))))
      (Prims.b2t
       (Prims.op_Equality
        Prims.int
        (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x2 @x0))
        (Prims.op_Subtraction
         (FStar.FiniteSet.Base.cardinality @x1 @x2)
         (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x0)))))))
    :pattern ((ApplyTT (Tm_abs_b3c9e14ff62725efe199e615b44267f0 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_b3c9e14ff62725efe199e615b44267f0))
  :named interpretation_Tm_abs_b3c9e14ff62725efe199e615b44267f0))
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
; interpretation_Tm_abs_bca7de96708039b8a36669da00e715a3
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(393,33-394,28); use=FStar.FiniteSet.Base.fsti(393,33-394,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_bca7de96708039b8a36669da00e715a3 @x1 @x2) @x0)
     (Prims.l_imp
      (FStar.FiniteSet.Base.equal @x1 @x2 @x0)
      (Prims.eq2 U_zero (FStar.FiniteSet.Base.set @x1) @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_bca7de96708039b8a36669da00e715a3 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_bca7de96708039b8a36669da00e715a3))
  :named interpretation_Tm_abs_bca7de96708039b8a36669da00e715a3))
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
; interpretation_Tm_abs_e4d5c27bd38008d0e077071f95fe27e7
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(403,24-403,99); use=FStar.FiniteSet.Base.fsti(403,24-403,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x1 @x2 @x3) @x0)
     (Prims.l_or
      (Prims.b2t (Prims.op_Negation (FStar.FiniteSet.Base.mem @x1 @x0 @x2)))
      (Prims.b2t (Prims.op_Negation (FStar.FiniteSet.Base.mem @x1 @x0 @x3)))))
    :pattern ((ApplyTT (Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_e4d5c27bd38008d0e077071f95fe27e7))
  :named interpretation_Tm_abs_e4d5c27bd38008d0e077071f95fe27e7))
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
; interpretation_Tm_abs_ec817f8cd782aa7907e72141ae619a8d
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(402,33-403,99); use=FStar.FiniteSet.Base.fsti(402,33-403,99)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_ec817f8cd782aa7907e72141ae619a8d @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_ec817f8cd782aa7907e72141ae619a8d @x1) @x0))
    :qid interpretation_Tm_abs_ec817f8cd782aa7907e72141ae619a8d))
  :named interpretation_Tm_abs_ec817f8cd782aa7907e72141ae619a8d))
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
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_b0c50d6719d1f2428a13f588d8825914))
   ;; def=FStar.FiniteSet.Base.fsti(402,2-403,99); use=FStar.FiniteSet.Base.fsti(402,2-403,99)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(403,4-403,99); use=FStar.FiniteSet.Base.fsti(403,4-403,99)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(403,4-403,18); use=FStar.FiniteSet.Base.fsti(403,4-403,18)
       (Valid
        ;; def=FStar.FiniteSet.Base.fsti(403,4-403,18); use=FStar.FiniteSet.Base.fsti(403,4-403,18)
        (FStar.FiniteSet.Base.disjoint @x0 @x1 @x2))
       ;; def=FStar.FiniteSet.Base.fsti(403,24-403,99); use=FStar.FiniteSet.Base.fsti(403,24-403,99)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 @x0)
          ;; def=FStar.FiniteSet.Base.fsti(403,66-403,98); use=FStar.FiniteSet.Base.fsti(403,66-403,98)
          (or
           (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
           (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))))
         :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x1))
         :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x2))
         :qid l_quant_interp_14a4f2dd780f01076459afa76216f1a1.1))))
     :pattern ((FStar.FiniteSet.Base.disjoint @x0 @x1 @x2))
     :qid l_quant_interp_14a4f2dd780f01076459afa76216f1a1)))
  :named l_quant_interp_14a4f2dd780f01076459afa76216f1a1))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_9a9925111eded2d594b8061e052188a0))
   ;; def=FStar.FiniteSet.Base.fsti(365,2-367,89); use=FStar.FiniteSet.Base.fsti(365,2-367,89)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(366,6-367,89); use=FStar.FiniteSet.Base.fsti(366,6-367,89)
      (and
       ;; def=FStar.FiniteSet.Base.fsti(366,6-366,132); use=FStar.FiniteSet.Base.fsti(366,6-366,132)
       (=
        (Prims.op_Addition
         (Prims.op_Addition
          (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.difference @x0 @x1 @x2))
          (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.difference @x0 @x2 @x1)))
         (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
        (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2)))
       ;; def=FStar.FiniteSet.Base.fsti(367,7-367,89); use=FStar.FiniteSet.Base.fsti(367,7-367,89)
       (=
        (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.difference @x0 @x1 @x2))
        (Prims.op_Subtraction
         (FStar.FiniteSet.Base.cardinality @x0 @x1)
         (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2))))))
     :pattern ((FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.difference @x0 @x1 @x2)))
     :qid l_quant_interp_2c7a17f96a005ac819149aab6a30ef79)))
  :named l_quant_interp_2c7a17f96a005ac819149aab6a30ef79))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_a81688f3fa539788bea288c8cfb70a6c))
   ;; def=FStar.FiniteSet.Base.fsti(393,2-394,28); use=FStar.FiniteSet.Base.fsti(393,2-394,28)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       ;; def=FStar.FiniteSet.Base.fsti(394,4-394,15); use=FStar.FiniteSet.Base.fsti(394,4-394,15)
       (Valid
        ;; def=FStar.FiniteSet.Base.fsti(394,4-394,15); use=FStar.FiniteSet.Base.fsti(394,4-394,15)
        (FStar.FiniteSet.Base.equal @x0 @x1 @x2)))
      ;; def=FStar.FiniteSet.Base.fsti(394,20-394,28); use=FStar.FiniteSet.Base.fsti(394,20-394,28)
      (= @x1 @x2))
     :pattern ((FStar.FiniteSet.Base.equal @x0 @x1 @x2))
     :qid l_quant_interp_2cfe73bfb2446a5dc80f833eadae07ea)))
  :named l_quant_interp_2cfe73bfb2446a5dc80f833eadae07ea))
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.subset; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(138,2-138,43); use=FStar.FiniteSet.Base.fst(138,2-138,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_47f4ce4b5019ee96e996c0ed566a1065 @x0 @x1 @x2)))
     ;; def=FStar.FiniteSet.Base.fst(138,2-138,43); use=FStar.FiniteSet.Base.fst(138,2-138,43)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 @x0)
         ;; def=FStar.FiniteSet.Base.fst(138,12-138,25); use=FStar.FiniteSet.Base.fst(138,12-138,25)
         (= (ApplyTT @x1 @x3) (BoxBool true)))
        ;; def=FStar.FiniteSet.Base.fst(138,30-138,43); use=FStar.FiniteSet.Base.fst(138,30-138,43)
        (= (ApplyTT @x2 @x3) (BoxBool true)))
       :qid l_quant_interp_5f068c27bef024312670805047cf7ddf.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_47f4ce4b5019ee96e996c0ed566a1065 @x0 @x1 @x2))))
    :qid l_quant_interp_5f068c27bef024312670805047cf7ddf))
  :named l_quant_interp_5f068c27bef024312670805047cf7ddf))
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_2b732e474d0be9bfabae7af392d527b9))
   ;; def=FStar.FiniteSet.Base.fsti(384,2-385,86); use=FStar.FiniteSet.Base.fsti(384,2-385,86)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(385,4-385,86); use=FStar.FiniteSet.Base.fsti(385,4-385,86)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(385,4-385,15); use=FStar.FiniteSet.Base.fsti(385,4-385,15)
       (Valid
        ;; def=FStar.FiniteSet.Base.fsti(385,4-385,15); use=FStar.FiniteSet.Base.fsti(385,4-385,15)
        (FStar.FiniteSet.Base.equal @x0 @x1 @x2))
       ;; def=FStar.FiniteSet.Base.fsti(385,21-385,86); use=FStar.FiniteSet.Base.fsti(385,21-385,86)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 @x0)
          ;; def=FStar.FiniteSet.Base.fsti(385,63-385,85); use=FStar.FiniteSet.Base.fsti(385,63-385,85)
          (iff
           ;; def=FStar.FiniteSet.Base.fsti(385,63-385,71); use=FStar.FiniteSet.Base.fsti(385,63-385,71)
           (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
           ;; def=FStar.FiniteSet.Base.fsti(385,77-385,85); use=FStar.FiniteSet.Base.fsti(385,77-385,85)
           (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2))))
         :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x1))
         :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x2))
         :qid l_quant_interp_838da3d725aa7ee73f5e951236865223.1))))
     :pattern ((FStar.FiniteSet.Base.equal @x0 @x1 @x2))
     :qid l_quant_interp_838da3d725aa7ee73f5e951236865223)))
  :named l_quant_interp_838da3d725aa7ee73f5e951236865223))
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(385,21-385,86); use=FStar.FiniteSet.Base.fsti(385,21-385,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_7496333d6afa32ad453db7953de61374 @x0 @x1 @x2)))
     ;; def=FStar.FiniteSet.Base.fsti(385,21-385,86); use=FStar.FiniteSet.Base.fsti(385,21-385,86)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x0)
        ;; def=FStar.FiniteSet.Base.fsti(385,63-385,85); use=FStar.FiniteSet.Base.fsti(385,63-385,85)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(385,63-385,71); use=FStar.FiniteSet.Base.fsti(385,63-385,71)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
         ;; def=FStar.FiniteSet.Base.fsti(385,77-385,85); use=FStar.FiniteSet.Base.fsti(385,77-385,85)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2))))
       :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x1))
       :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x2))
       :qid l_quant_interp_af639a9aa63692ba60808751b0259c9c.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_7496333d6afa32ad453db7953de61374 @x0 @x1 @x2))))
    :qid l_quant_interp_af639a9aa63692ba60808751b0259c9c))
  :named l_quant_interp_af639a9aa63692ba60808751b0259c9c))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_6a8a5bdc854457badf1a968c870b7442))
   ;; def=FStar.FiniteSet.Base.fsti(375,2-376,86); use=FStar.FiniteSet.Base.fsti(375,2-376,86)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(376,4-376,86); use=FStar.FiniteSet.Base.fsti(376,4-376,86)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(376,4-376,16); use=FStar.FiniteSet.Base.fsti(376,4-376,16)
       (Valid
        ;; def=FStar.FiniteSet.Base.fsti(376,4-376,16); use=FStar.FiniteSet.Base.fsti(376,4-376,16)
        (FStar.FiniteSet.Base.subset @x0 @x1 @x2))
       ;; def=FStar.FiniteSet.Base.fsti(376,22-376,86); use=FStar.FiniteSet.Base.fsti(376,22-376,86)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 @x0)
           ;; def=FStar.FiniteSet.Base.fsti(376,64-376,72); use=FStar.FiniteSet.Base.fsti(376,64-376,72)
           (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
          ;; def=FStar.FiniteSet.Base.fsti(376,77-376,85); use=FStar.FiniteSet.Base.fsti(376,77-376,85)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))
         :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x1))
         :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x2))
         :qid l_quant_interp_b1b0ef313eca7cc7c9722786e03c33fe.1))))
     :pattern ((FStar.FiniteSet.Base.subset @x0 @x1 @x2))
     :qid l_quant_interp_b1b0ef313eca7cc7c9722786e03c33fe)))
  :named l_quant_interp_b1b0ef313eca7cc7c9722786e03c33fe))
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(403,24-403,99); use=FStar.FiniteSet.Base.fsti(403,24-403,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x0 @x1 @x2)))
     ;; def=FStar.FiniteSet.Base.fsti(403,24-403,99); use=FStar.FiniteSet.Base.fsti(403,24-403,99)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x0)
        ;; def=FStar.FiniteSet.Base.fsti(403,66-403,98); use=FStar.FiniteSet.Base.fsti(403,66-403,98)
        (or
         (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
         (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))))
       :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x1))
       :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x2))
       :qid l_quant_interp_f1d369053974c3ba343add6f6c503522.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x0 @x1 @x2))))
    :qid l_quant_interp_f1d369053974c3ba343add6f6c503522))
  :named l_quant_interp_f1d369053974c3ba343add6f6c503522))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(376,22-376,86); use=FStar.FiniteSet.Base.fsti(376,22-376,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_6cb311574e99d6639e3074dc0669842a @x0 @x1 @x2)))
     ;; def=FStar.FiniteSet.Base.fsti(376,22-376,86); use=FStar.FiniteSet.Base.fsti(376,22-376,86)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 @x0)
         ;; def=FStar.FiniteSet.Base.fsti(376,64-376,72); use=FStar.FiniteSet.Base.fsti(376,64-376,72)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(376,77-376,85); use=FStar.FiniteSet.Base.fsti(376,77-376,85)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))
       :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x1))
       :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x2))
       :qid l_quant_interp_f5a6f699db58c8bb5f00491be3a6fa89.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_6cb311574e99d6639e3074dc0669842a @x0 @x1 @x2))))
    :qid l_quant_interp_f5a6f699db58c8bb5f00491be3a6fa89))
  :named l_quant_interp_f5a6f699db58c8bb5f00491be3a6fa89))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.union_lists; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(99,61-99,131); use=FStar.FiniteSet.Base.fst(99,61-99,131)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4f66bcd1a830e3bf9add569516731d3d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4f66bcd1a830e3bf9add569516731d3d))
  :named refinement_kinding_Tm_refine_4f66bcd1a830e3bf9add569516731d3d))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.all_finite_set_facts; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.all_finite_set_facts @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.all_finite_set_facts @u0))
    :qid typing_FStar.FiniteSet.Base.all_finite_set_facts))
  :named typing_FStar.FiniteSet.Base.all_finite_set_facts))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.difference_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.difference_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.difference_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.difference_cardinality_fact))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.difference_doesnt_include_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.difference_doesnt_include_fact @u0))
    :qid typing_FStar.FiniteSet.Base.difference_doesnt_include_fact))
  :named typing_FStar.FiniteSet.Base.difference_doesnt_include_fact))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.disjoint_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.disjoint_fact @u0))
    :qid typing_FStar.FiniteSet.Base.disjoint_fact))
  :named typing_FStar.FiniteSet.Base.disjoint_fact))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.equal; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(144,4-144,9); use=FStar.FiniteSet.Base.fst(144,4-144,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.FiniteSet.Base.set @x0))
      (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.equal @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.FiniteSet.Base.equal @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.equal))
  :named typing_FStar.FiniteSet.Base.equal))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.equal_extensionality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.equal_extensionality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.equal_extensionality_fact))
  :named typing_FStar.FiniteSet.Base.equal_extensionality_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.equal_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.equal_fact @u0))
    :qid typing_FStar.FiniteSet.Base.equal_fact))
  :named typing_FStar.FiniteSet.Base.equal_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_contains_argument_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_contains_argument_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_contains_argument_fact))
  :named typing_FStar.FiniteSet.Base.insert_contains_argument_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_contains_fact))
  :named typing_FStar.FiniteSet.Base.insert_contains_fact))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_member_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_member_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_member_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.insert_member_cardinality_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.intersection_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.intersection_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.intersection_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.intersection_cardinality_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.intersection_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.intersection_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.intersection_contains_fact))
  :named typing_FStar.FiniteSet.Base.intersection_contains_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0))
    :qid typing_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
  :named typing_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0))
    :qid typing_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
  :named typing_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.singleton_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.singleton_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.singleton_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.singleton_cardinality_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.singleton_contains_argument_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.singleton_contains_argument_fact @u0))
    :qid typing_FStar.FiniteSet.Base.singleton_contains_argument_fact))
  :named typing_FStar.FiniteSet.Base.singleton_contains_argument_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.singleton_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.singleton_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.singleton_contains_fact))
  :named typing_FStar.FiniteSet.Base.singleton_contains_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.subset; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(137,4-137,10); use=FStar.FiniteSet.Base.fst(137,4-137,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.FiniteSet.Base.set @x0))
      (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.subset @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.FiniteSet.Base.subset @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.subset))
  :named typing_FStar.FiniteSet.Base.subset))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.subset_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.subset_fact @u0))
    :qid typing_FStar.FiniteSet.Base.subset_fact))
  :named typing_FStar.FiniteSet.Base.subset_fact))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
  :named typing_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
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
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_contains_fact))
  :named typing_FStar.FiniteSet.Base.union_contains_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_idempotent_left_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_idempotent_left_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_idempotent_left_fact))
  :named typing_FStar.FiniteSet.Base.union_idempotent_left_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_idempotent_right_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_idempotent_right_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_idempotent_right_fact))
  :named typing_FStar.FiniteSet.Base.union_idempotent_right_fact))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_of_disjoint_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_of_disjoint_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_of_disjoint_fact))
  :named typing_FStar.FiniteSet.Base.union_of_disjoint_fact))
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
; typing_Tm_abs_0209af1c58be300a103c619a6669bbe8
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_0209af1c58be300a103c619a6669bbe8 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_0209af1c58be300a103c619a6669bbe8))
; typing_Tm_abs_04a78d7237469b3ebaf82f12e9536c35
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(365,33-367,89); use=FStar.FiniteSet.Base.fsti(365,33-367,89)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_04a78d7237469b3ebaf82f12e9536c35 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_04a78d7237469b3ebaf82f12e9536c35 @x0))
    :qid typing_Tm_abs_04a78d7237469b3ebaf82f12e9536c35))
  :named typing_Tm_abs_04a78d7237469b3ebaf82f12e9536c35))
; typing_Tm_abs_05821454cc07a24e57af36af72bac3a0
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_05821454cc07a24e57af36af72bac3a0 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_05821454cc07a24e57af36af72bac3a0))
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
; typing_Tm_abs_113e3d8e818c62d675e1801f17dddd16
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(375,33-376,86); use=FStar.FiniteSet.Base.fsti(375,33-376,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_113e3d8e818c62d675e1801f17dddd16 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_113e3d8e818c62d675e1801f17dddd16 @x0 @x1))
    :qid typing_Tm_abs_113e3d8e818c62d675e1801f17dddd16))
  :named typing_Tm_abs_113e3d8e818c62d675e1801f17dddd16))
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
; typing_Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c))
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
; typing_Tm_abs_1c8efbf7de1b13da0242e727bba831be
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_1c8efbf7de1b13da0242e727bba831be Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_1c8efbf7de1b13da0242e727bba831be))
; typing_Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(384,33-385,86); use=FStar.FiniteSet.Base.fsti(384,33-385,86)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7 @x0))
    :qid typing_Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7))
  :named typing_Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7))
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
; typing_Tm_abs_2226c2b9d8afa24bce571d7925345c66
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_2226c2b9d8afa24bce571d7925345c66 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_2226c2b9d8afa24bce571d7925345c66))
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
; typing_Tm_abs_25387e48948dfea511a0a1db4d011337
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_25387e48948dfea511a0a1db4d011337 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_25387e48948dfea511a0a1db4d011337))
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
; typing_Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(402,33-403,99); use=FStar.FiniteSet.Base.fsti(402,33-403,99)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8 @x0 @x1))
    :qid typing_Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8))
  :named typing_Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8))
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
; typing_Tm_abs_2b732e474d0be9bfabae7af392d527b9
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_2b732e474d0be9bfabae7af392d527b9 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_2b732e474d0be9bfabae7af392d527b9))
; typing_Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628))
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
; typing_Tm_abs_3180c18d90a3dfac8aad194c836b60f5
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(375,33-376,86); use=FStar.FiniteSet.Base.fsti(375,33-376,86)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_3180c18d90a3dfac8aad194c836b60f5 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_3180c18d90a3dfac8aad194c836b60f5 @x0))
    :qid typing_Tm_abs_3180c18d90a3dfac8aad194c836b60f5))
  :named typing_Tm_abs_3180c18d90a3dfac8aad194c836b60f5))
; typing_Tm_abs_35c28690bc18e850364e9a7409b15ae0
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_35c28690bc18e850364e9a7409b15ae0 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_35c28690bc18e850364e9a7409b15ae0))
; typing_Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead))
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
; typing_Tm_abs_47f4ce4b5019ee96e996c0ed566a1065
;;; Fact-ids: Name FStar.FiniteSet.Base.subset; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fst(138,2-138,43); use=FStar.FiniteSet.Base.fst(138,2-138,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_47f4ce4b5019ee96e996c0ed566a1065 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_47f4ce4b5019ee96e996c0ed566a1065 @x0 @x1 @x2))
    :qid typing_Tm_abs_47f4ce4b5019ee96e996c0ed566a1065))
  :named typing_Tm_abs_47f4ce4b5019ee96e996c0ed566a1065))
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
; typing_Tm_abs_4b9cb388d2197913b463b889e06d4be8
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_4b9cb388d2197913b463b889e06d4be8 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_4b9cb388d2197913b463b889e06d4be8))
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
; typing_Tm_abs_5d1cefd81357a483d4f58c635b575d75
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(393,33-394,28); use=FStar.FiniteSet.Base.fsti(393,33-394,28)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_5d1cefd81357a483d4f58c635b575d75 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_5d1cefd81357a483d4f58c635b575d75 @x0))
    :qid typing_Tm_abs_5d1cefd81357a483d4f58c635b575d75))
  :named typing_Tm_abs_5d1cefd81357a483d4f58c635b575d75))
; typing_Tm_abs_614899ea70c63f281968c3ef3775e082
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_614899ea70c63f281968c3ef3775e082 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_614899ea70c63f281968c3ef3775e082))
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
; typing_Tm_abs_6a8a5bdc854457badf1a968c870b7442
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_6a8a5bdc854457badf1a968c870b7442 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_6a8a5bdc854457badf1a968c870b7442))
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
; typing_Tm_abs_6cb311574e99d6639e3074dc0669842a
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(376,22-376,86); use=FStar.FiniteSet.Base.fsti(376,22-376,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_6cb311574e99d6639e3074dc0669842a @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_6cb311574e99d6639e3074dc0669842a @x0 @x1 @x2))
    :qid typing_Tm_abs_6cb311574e99d6639e3074dc0669842a))
  :named typing_Tm_abs_6cb311574e99d6639e3074dc0669842a))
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
; typing_Tm_abs_7496333d6afa32ad453db7953de61374
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(385,21-385,86); use=FStar.FiniteSet.Base.fsti(385,21-385,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_7496333d6afa32ad453db7953de61374 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_7496333d6afa32ad453db7953de61374 @x0 @x1 @x2))
    :qid typing_Tm_abs_7496333d6afa32ad453db7953de61374))
  :named typing_Tm_abs_7496333d6afa32ad453db7953de61374))
; typing_Tm_abs_75e468fe3e835ccbd205b7b44045c8fd
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_75e468fe3e835ccbd205b7b44045c8fd Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_75e468fe3e835ccbd205b7b44045c8fd))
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
; typing_Tm_abs_98e2961b35625abb3a0e9132b1ce5db1
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_98e2961b35625abb3a0e9132b1ce5db1 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_98e2961b35625abb3a0e9132b1ce5db1))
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
; typing_Tm_abs_9a9925111eded2d594b8061e052188a0
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_9a9925111eded2d594b8061e052188a0 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_9a9925111eded2d594b8061e052188a0))
; typing_Tm_abs_9e103e1a1c7618d97cea7622fc181e64
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_9e103e1a1c7618d97cea7622fc181e64 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_9e103e1a1c7618d97cea7622fc181e64))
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
; typing_Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff))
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
; typing_Tm_abs_a81688f3fa539788bea288c8cfb70a6c
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_a81688f3fa539788bea288c8cfb70a6c Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_a81688f3fa539788bea288c8cfb70a6c))
; typing_Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a))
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
; typing_Tm_abs_ac13d37da711d6da5ba7669a11ea83dd
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(384,33-385,86); use=FStar.FiniteSet.Base.fsti(384,33-385,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_ac13d37da711d6da5ba7669a11ea83dd @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_ac13d37da711d6da5ba7669a11ea83dd @x0 @x1))
    :qid typing_Tm_abs_ac13d37da711d6da5ba7669a11ea83dd))
  :named typing_Tm_abs_ac13d37da711d6da5ba7669a11ea83dd))
; typing_Tm_abs_b0c50d6719d1f2428a13f588d8825914
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_b0c50d6719d1f2428a13f588d8825914 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_b0c50d6719d1f2428a13f588d8825914))
; typing_Tm_abs_b2acadf15e36de7a6e3ca1b473b193da
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_b2acadf15e36de7a6e3ca1b473b193da Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_b2acadf15e36de7a6e3ca1b473b193da))
; typing_Tm_abs_b3c9e14ff62725efe199e615b44267f0
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(365,33-367,89); use=FStar.FiniteSet.Base.fsti(365,33-367,89)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_b3c9e14ff62725efe199e615b44267f0 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_b3c9e14ff62725efe199e615b44267f0 @x0 @x1))
    :qid typing_Tm_abs_b3c9e14ff62725efe199e615b44267f0))
  :named typing_Tm_abs_b3c9e14ff62725efe199e615b44267f0))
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
; typing_Tm_abs_bca7de96708039b8a36669da00e715a3
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(393,33-394,28); use=FStar.FiniteSet.Base.fsti(393,33-394,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_bca7de96708039b8a36669da00e715a3 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_bca7de96708039b8a36669da00e715a3 @x0 @x1))
    :qid typing_Tm_abs_bca7de96708039b8a36669da00e715a3))
  :named typing_Tm_abs_bca7de96708039b8a36669da00e715a3))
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
; typing_Tm_abs_c1e49b27ff3fac15895ae558ebb724f6
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_c1e49b27ff3fac15895ae558ebb724f6 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_c1e49b27ff3fac15895ae558ebb724f6))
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
; typing_Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9))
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
; typing_Tm_abs_ded3021ca860463767f9f68f262fc957
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_ded3021ca860463767f9f68f262fc957 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_ded3021ca860463767f9f68f262fc957))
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
; typing_Tm_abs_e4d5c27bd38008d0e077071f95fe27e7
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(403,24-403,99); use=FStar.FiniteSet.Base.fsti(403,24-403,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x0 @x1 @x2))
    :qid typing_Tm_abs_e4d5c27bd38008d0e077071f95fe27e7))
  :named typing_Tm_abs_e4d5c27bd38008d0e077071f95fe27e7))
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
; typing_Tm_abs_ec817f8cd782aa7907e72141ae619a8d
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(402,33-403,99); use=FStar.FiniteSet.Base.fsti(402,33-403,99)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_ec817f8cd782aa7907e72141ae619a8d @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_ec817f8cd782aa7907e72141ae619a8d @x0))
    :qid typing_Tm_abs_ec817f8cd782aa7907e72141ae619a8d))
  :named typing_Tm_abs_ec817f8cd782aa7907e72141ae619a8d))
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
;     (forall (pure_result: Prims.unit). FStar.FiniteSet.Base.all_finite_set_facts ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.FiniteSet.Base.empty_set_contains_no_elements_fact ==>
;         (forall (pure_result: Prims.unit).
;             FStar.FiniteSet.Base.length_zero_fact ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.FiniteSet.Base.singleton_contains_argument_fact ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.FiniteSet.Base.singleton_contains_fact ==>
;                     (forall (pure_result: Prims.unit).
;                         FStar.FiniteSet.Base.singleton_cardinality_fact ==>
;                         (forall (pure_result: Prims.unit).
;                             FStar.FiniteSet.Base.insert_fact ==>
;                             (forall (pure_result: Prims.unit).
;                                 FStar.FiniteSet.Base.insert_contains_argument_fact ==>
;                                 (forall (pure_result: Prims.unit).
;                                     FStar.FiniteSet.Base.insert_contains_fact ==>
;                                     (forall (pure_result: Prims.unit).
;                                         FStar.FiniteSet.Base.insert_member_cardinality_fact ==>
;                                         (forall (pure_result: Prims.unit).
;                                             FStar.FiniteSet.Base.insert_nonmember_cardinality_fact ==>
;                                             (forall (pure_result: Prims.unit).
;                                                 FStar.FiniteSet.Base.union_contains_fact ==>
;                                                 (forall (pure_result: Prims.unit).
;                                                     FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact ==>
;                                                     (forall (pure_result: Prims.unit).
;                                                         FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact ==>
;                                                         (forall (pure_result: Prims.unit).
;                                                             FStar.FiniteSet.Base.union_of_disjoint_fact ==>
;                                                             (forall (pure_result: Prims.unit).
;                                                                 FStar.FiniteSet.Base.intersection_contains_fact ==>
;                                                                 (forall (pure_result: Prims.unit).
;                                                                     FStar.FiniteSet.Base.union_idempotent_right_fact ==>
;                                                                     (forall (pure_result:
;                                                                         Prims.unit).
;                                                                         FStar.FiniteSet.Base.union_idempotent_left_fact ==>
;                                                                         (forall (pure_result:
;                                                                             Prims.unit).
;                                                                             FStar.FiniteSet.Base.intersection_idempotent_right_fact ==>
;                                                                             (forall (pure_result:
;                                                                                 Prims.unit).
;                                                                                 FStar.FiniteSet.Base.intersection_idempotent_left_fact ==>
;                                                                                 (forall (pure_result:
;                                                                                     Prims.unit).
;                                                                                     FStar.FiniteSet.Base.intersection_cardinality_fact ==>
;                                                                                     (forall (pure_result:
;                                                                                         Prims.unit).
;                                                                                         FStar.FiniteSet.Base.difference_contains_fact ==>
;                                                                                         (forall (pure_result:
;                                                                                             Prims.unit)
;                                                                                           .
;                                                                                             FStar.FiniteSet.Base.difference_doesnt_include_fact ==>
;                                                                                             (forall (pure_result:
;                                                                                                 Prims.unit)
;                                                                                               .
;                                                                                                 FStar.FiniteSet.Base.difference_cardinality_fact ==>
;                                                                                                 (forall
;                                                                                                     (pure_result:
;                                                                                                     Prims.unit)
;                                                                                                   .
;                                                                                                     FStar.FiniteSet.Base.subset_fact ==>
;                                                                                                     (
;                                                                                                       forall
;                                                                                                         (pure_result:
;                                                                                                         Prims.unit)
;                                                                                                       .
;                                                                                                         FStar.FiniteSet.Base.equal_fact ==>
;                                                                                                         (
;                                                                                                           forall
;                                                                                                             (pure_result:
;                                                                                                             Prims.unit)
;                                                                                                           .
;                                                                                                             FStar.FiniteSet.Base.equal_extensionality_fact ==>
;                                                                                                             (
;                                                                                                               forall
;                                                                                                                 (pure_result:
;                                                                                                                 Prims.unit)
;                                                                                                               .
;                                                                                                                 FStar.FiniteSet.Base.disjoint_fact ==>
;                                                                                                                 (
;                                                                                                                   forall
;                                                                                                                     (pure_result:
;                                                                                                                     Prims.unit)
;                                                                                                                   .
;                                                                                                                     FStar.FiniteSet.Base.insert_remove_fact ==>
;                                                                                                                     (
;                                                                                                                       forall
;                                                                                                                         (pure_result:
;                                                                                                                         Prims.unit)
;                                                                                                                       .
;                                                                                                                         FStar.FiniteSet.Base.remove_insert_fact ==>
;                                                                                                                         (
;                                                                                                                           forall
;                                                                                                                             (pure_result:
;                                                                                                                             Prims.unit)
;                                                                                                                           .
;                                                                                                                             FStar.FiniteSet.Base.set_as_list_cardinality_fact ==>
;                                                                                                                             p
;                                                                                                                               pure_result
; 
;                                                                                                                         )
;                                                                                                                     )
;                                                                                                                 )
;                                                                                                             )
;                                                                                                         )
;                                                                                                     )
;                                                                                                 ))))
;                                                                                 ))))))))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let all_finite_set_facts_lemma’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(452,2-481,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FiniteSet.Base.fst(451,42-451,64); use=FStar.FiniteSet.Base.fst(452,2-481,34)
              (or
               label_2
               ;; def=FStar.FiniteSet.Base.fst(451,42-451,64); use=FStar.FiniteSet.Base.fst(452,2-481,34)
               (Valid
                ;; def=FStar.FiniteSet.Base.fst(451,42-451,64); use=FStar.FiniteSet.Base.fst(452,2-481,34)
                (FStar.FiniteSet.Base.all_finite_set_facts Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(452,2-481,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(452,2-481,34)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(452,2-481,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(452,2-481,34)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(452,2-452,38)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=FStar.FiniteSet.Base.fst(166,8-166,45); use=FStar.FiniteSet.Base.fst(452,2-452,38)
             (Valid
              ;; def=FStar.FiniteSet.Base.fst(166,8-166,45); use=FStar.FiniteSet.Base.fst(452,2-452,38)
              (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact Dummy_value)))
            ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(453,2-453,19)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 Prims.unit)
                ;; def=FStar.FiniteSet.Base.fst(170,8-170,26); use=FStar.FiniteSet.Base.fst(453,2-453,19)
                (Valid
                 ;; def=FStar.FiniteSet.Base.fst(170,8-170,26); use=FStar.FiniteSet.Base.fst(453,2-453,19)
                 (FStar.FiniteSet.Base.length_zero_fact Dummy_value)))
               ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(454,2-454,35)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Prims.unit)
                   ;; def=FStar.FiniteSet.Base.fst(184,8-184,42); use=FStar.FiniteSet.Base.fst(454,2-454,35)
                   (Valid
                    ;; def=FStar.FiniteSet.Base.fst(184,8-184,42); use=FStar.FiniteSet.Base.fst(454,2-454,35)
                    (FStar.FiniteSet.Base.singleton_contains_argument_fact Dummy_value)))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(455,2-455,26)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 Prims.unit)
                      ;; def=FStar.FiniteSet.Base.fst(188,8-188,33); use=FStar.FiniteSet.Base.fst(455,2-455,26)
                      (Valid
                       ;; def=FStar.FiniteSet.Base.fst(188,8-188,33); use=FStar.FiniteSet.Base.fst(455,2-455,26)
                       (FStar.FiniteSet.Base.singleton_contains_fact Dummy_value)))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(456,2-456,29)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.unit)
                         ;; def=FStar.FiniteSet.Base.fst(201,8-201,36); use=FStar.FiniteSet.Base.fst(456,2-456,29)
                         (Valid
                          ;; def=FStar.FiniteSet.Base.fst(201,8-201,36); use=FStar.FiniteSet.Base.fst(456,2-456,29)
                          (FStar.FiniteSet.Base.singleton_cardinality_fact Dummy_value)))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(457,2-457,14)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 Prims.unit)
                            ;; def=FStar.FiniteSet.Base.fst(209,8-209,21); use=FStar.FiniteSet.Base.fst(457,2-457,14)
                            (Valid
                             ;; def=FStar.FiniteSet.Base.fst(209,8-209,21); use=FStar.FiniteSet.Base.fst(457,2-457,14)
                             (FStar.FiniteSet.Base.insert_fact Dummy_value)))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(458,2-458,32)
                           (forall ((@x8 Term))
                            (! (implies
                              (and
                               (HasType @x8 Prims.unit)
                               ;; def=FStar.FiniteSet.Base.fst(213,8-213,39); use=FStar.FiniteSet.Base.fst(458,2-458,32)
                               (Valid
                                ;; def=FStar.FiniteSet.Base.fst(213,8-213,39); use=FStar.FiniteSet.Base.fst(458,2-458,32)
                                (FStar.FiniteSet.Base.insert_contains_argument_fact Dummy_value)))
                              ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(459,2-459,23)
                              (forall ((@x9 Term))
                               (! (implies
                                 (and
                                  (HasType @x9 Prims.unit)
                                  ;; def=FStar.FiniteSet.Base.fst(217,8-217,30); use=FStar.FiniteSet.Base.fst(459,2-459,23)
                                  (Valid
                                   ;; def=FStar.FiniteSet.Base.fst(217,8-217,30); use=FStar.FiniteSet.Base.fst(459,2-459,23)
                                   (FStar.FiniteSet.Base.insert_contains_fact Dummy_value)))
                                 ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(460,2-460,33)
                                 (forall ((@x10 Term))
                                  (! (implies
                                    (and
                                     (HasType @x10 Prims.unit)
                                     ;; def=FStar.FiniteSet.Base.fst(235,8-235,40); use=FStar.FiniteSet.Base.fst(460,2-460,33)
                                     (Valid
                                      ;; def=FStar.FiniteSet.Base.fst(235,8-235,40); use=FStar.FiniteSet.Base.fst(460,2-460,33)
                                      (FStar.FiniteSet.Base.insert_member_cardinality_fact
                                       Dummy_value)))
                                    ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(461,2-461,36)
                                    (forall ((@x11 Term))
                                     (! (implies
                                       (and
                                        (HasType @x11 Prims.unit)
                                        ;; def=FStar.FiniteSet.Base.fst(245,8-245,43); use=FStar.FiniteSet.Base.fst(461,2-461,36)
                                        (Valid
                                         ;; def=FStar.FiniteSet.Base.fst(245,8-245,43); use=FStar.FiniteSet.Base.fst(461,2-461,36)
                                         (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact
                                          Dummy_value)))
                                       ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(462,2-462,22)
                                       (forall ((@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType @x12 Prims.unit)
                                           ;; def=FStar.FiniteSet.Base.fst(255,8-255,29); use=FStar.FiniteSet.Base.fst(462,2-462,22)
                                           (Valid
                                            ;; def=FStar.FiniteSet.Base.fst(255,8-255,29); use=FStar.FiniteSet.Base.fst(462,2-462,22)
                                            (FStar.FiniteSet.Base.union_contains_fact Dummy_value)))
                                          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(463,2-463,50)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (and
                                              (HasType @x13 Prims.unit)
                                              ;; def=FStar.FiniteSet.Base.fst(259,8-259,57); use=FStar.FiniteSet.Base.fst(463,2-463,50)
                                              (Valid
                                               ;; def=FStar.FiniteSet.Base.fst(259,8-259,57); use=FStar.FiniteSet.Base.fst(463,2-463,50)
                                               (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact
                                                Dummy_value)))
                                             ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(464,2-464,51)
                                             (forall ((@x14 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x14 Prims.unit)
                                                 ;; def=FStar.FiniteSet.Base.fst(263,8-263,58); use=FStar.FiniteSet.Base.fst(464,2-464,51)
                                                 (Valid
                                                  ;; def=FStar.FiniteSet.Base.fst(263,8-263,58); use=FStar.FiniteSet.Base.fst(464,2-464,51)
                                                  (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact
                                                   Dummy_value)))
                                                ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(465,2-465,25)
                                                (forall ((@x15 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x15 Prims.unit)
                                                    ;; def=FStar.FiniteSet.Base.fst(267,8-267,32); use=FStar.FiniteSet.Base.fst(465,2-465,25)
                                                    (Valid
                                                     ;; def=FStar.FiniteSet.Base.fst(267,8-267,32); use=FStar.FiniteSet.Base.fst(465,2-465,25)
                                                     (FStar.FiniteSet.Base.union_of_disjoint_fact
                                                      Dummy_value)))
                                                   ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(466,2-466,29)
                                                   (forall ((@x16 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x16 Prims.unit)
                                                       ;; def=FStar.FiniteSet.Base.fst(277,8-277,36); use=FStar.FiniteSet.Base.fst(466,2-466,29)
                                                       (Valid
                                                        ;; def=FStar.FiniteSet.Base.fst(277,8-277,36); use=FStar.FiniteSet.Base.fst(466,2-466,29)
                                                        (FStar.FiniteSet.Base.intersection_contains_fact
                                                         Dummy_value)))
                                                      ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(467,2-467,30)
                                                      (forall ((@x17 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType @x17 Prims.unit)
                                                          ;; def=FStar.FiniteSet.Base.fst(281,8-281,37); use=FStar.FiniteSet.Base.fst(467,2-467,30)
                                                          (Valid
                                                           ;; def=FStar.FiniteSet.Base.fst(281,8-281,37); use=FStar.FiniteSet.Base.fst(467,2-467,30)
                                                           (FStar.FiniteSet.Base.union_idempotent_right_fact
                                                            Dummy_value)))
                                                         ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(468,2-468,29)
                                                         (forall ((@x18 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType @x18 Prims.unit)
                                                             ;; def=FStar.FiniteSet.Base.fst(286,8-286,36); use=FStar.FiniteSet.Base.fst(468,2-468,29)
                                                             (Valid
                                                              ;; def=FStar.FiniteSet.Base.fst(286,8-286,36); use=FStar.FiniteSet.Base.fst(468,2-468,29)
                                                              (FStar.FiniteSet.Base.union_idempotent_left_fact
                                                               Dummy_value)))
                                                            ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(469,2-469,37)
                                                            (forall ((@x19 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x19 Prims.unit)
                                                                ;; def=FStar.FiniteSet.Base.fst(291,8-291,44); use=FStar.FiniteSet.Base.fst(469,2-469,37)
                                                                (Valid
                                                                 ;; def=FStar.FiniteSet.Base.fst(291,8-291,44); use=FStar.FiniteSet.Base.fst(469,2-469,37)
                                                                 (FStar.FiniteSet.Base.intersection_idempotent_right_fact
                                                                  Dummy_value)))
                                                               ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(470,2-470,36)
                                                               (forall ((@x20 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType @x20 Prims.unit)
                                                                   ;; def=FStar.FiniteSet.Base.fst(296,8-296,43); use=FStar.FiniteSet.Base.fst(470,2-470,36)
                                                                   (Valid
                                                                    ;; def=FStar.FiniteSet.Base.fst(296,8-296,43); use=FStar.FiniteSet.Base.fst(470,2-470,36)
                                                                    (FStar.FiniteSet.Base.intersection_idempotent_left_fact
                                                                     Dummy_value)))
                                                                  ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(471,2-471,32)
                                                                  (forall ((@x21 Term))
                                                                   (! (implies
                                                                     (and
                                                                      (HasType @x21 Prims.unit)
                                                                      ;; def=FStar.FiniteSet.Base.fst(347,8-347,39); use=FStar.FiniteSet.Base.fst(471,2-471,32)
                                                                      (Valid
                                                                       ;; def=FStar.FiniteSet.Base.fst(347,8-347,39); use=FStar.FiniteSet.Base.fst(471,2-471,32)
                                                                       (FStar.FiniteSet.Base.intersection_cardinality_fact
                                                                        Dummy_value)))
                                                                     ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(472,2-472,27)
                                                                     (forall ((@x22 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType @x22 Prims.unit)
                                                                         ;; def=FStar.FiniteSet.Base.fst(354,8-354,34); use=FStar.FiniteSet.Base.fst(472,2-472,27)
                                                                         (Valid
                                                                          ;; def=FStar.FiniteSet.Base.fst(354,8-354,34); use=FStar.FiniteSet.Base.fst(472,2-472,27)
                                                                          (FStar.FiniteSet.Base.difference_contains_fact
                                                                           Dummy_value)))
                                                                        ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(473,2-473,33)
                                                                        (forall ((@x23 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType @x23 Prims.unit)
                                                                            ;; def=FStar.FiniteSet.Base.fst(358,8-358,40); use=FStar.FiniteSet.Base.fst(473,2-473,33)
                                                                            (Valid
                                                                             ;; def=FStar.FiniteSet.Base.fst(358,8-358,40); use=FStar.FiniteSet.Base.fst(473,2-473,33)
                                                                             (FStar.FiniteSet.Base.difference_doesnt_include_fact
                                                                              Dummy_value)))
                                                                           ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(474,2-474,30)
                                                                           (forall ((@x24 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x24
                                                                                Prims.unit)
                                                                               ;; def=FStar.FiniteSet.Base.fst(372,8-372,37); use=FStar.FiniteSet.Base.fst(474,2-474,30)
                                                                               (Valid
                                                                                ;; def=FStar.FiniteSet.Base.fst(372,8-372,37); use=FStar.FiniteSet.Base.fst(474,2-474,30)
                                                                                (FStar.FiniteSet.Base.difference_cardinality_fact
                                                                                 Dummy_value)))
                                                                              ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(475,2-475,14)
                                                                              (forall ((@x25 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x25
                                                                                   Prims.unit)
                                                                                  ;; def=FStar.FiniteSet.Base.fst(388,8-388,21); use=FStar.FiniteSet.Base.fst(475,2-475,14)
                                                                                  (Valid
                                                                                   ;; def=FStar.FiniteSet.Base.fst(388,8-388,21); use=FStar.FiniteSet.Base.fst(475,2-475,14)
                                                                                   (FStar.FiniteSet.Base.subset_fact
                                                                                    Dummy_value)))
                                                                                 ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(476,2-476,13)
                                                                                 (forall
                                                                                   ((@x26 Term))
                                                                                  (! (implies
                                                                                    (and
                                                                                     (HasType
                                                                                      @x26
                                                                                      Prims.unit)
                                                                                     ;; def=FStar.FiniteSet.Base.fst(393,8-393,20); use=FStar.FiniteSet.Base.fst(476,2-476,13)
                                                                                     (Valid
                                                                                      ;; def=FStar.FiniteSet.Base.fst(393,8-393,20); use=FStar.FiniteSet.Base.fst(476,2-476,13)
                                                                                      (FStar.FiniteSet.Base.equal_fact
                                                                                       Dummy_value)))
                                                                                    ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(477,2-477,28)
                                                                                    (forall
                                                                                      ((@x27 Term))
                                                                                     (! (implies
                                                                                       (and
                                                                                        (HasType
                                                                                         @x27
                                                                                         Prims.unit)
                                                                                        ;; def=FStar.FiniteSet.Base.fst(404,8-404,35); use=FStar.FiniteSet.Base.fst(477,2-477,28)
                                                                                        (Valid
                                                                                         ;; def=FStar.FiniteSet.Base.fst(404,8-404,35); use=FStar.FiniteSet.Base.fst(477,2-477,28)
                                                                                         (FStar.FiniteSet.Base.equal_extensionality_fact
                                                                                          Dummy_value)))
                                                                                       ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(478,2-478,16)
                                                                                       (forall
                                                                                         ((@x28 Term))
                                                                                        (! (implies
                                                                                          (and
                                                                                           (HasType
                                                                                            @x28
                                                                                            Prims.unit)
                                                                                           ;; def=FStar.FiniteSet.Base.fst(408,8-408,23); use=FStar.FiniteSet.Base.fst(478,2-478,16)
                                                                                           (Valid
                                                                                            ;; def=FStar.FiniteSet.Base.fst(408,8-408,23); use=FStar.FiniteSet.Base.fst(478,2-478,16)
                                                                                            (FStar.FiniteSet.Base.disjoint_fact
                                                                                             Dummy_value)))
                                                                                          ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(479,2-479,21)
                                                                                          (forall
                                                                                            ((@x29
                                                                                              Term))
                                                                                           (! (implies
                                                                                             (and
                                                                                              (HasType
                                                                                               @x29
                                                                                               Prims.unit)
                                                                                              ;; def=FStar.FiniteSet.Base.fst(429,8-429,28); use=FStar.FiniteSet.Base.fst(479,2-479,21)
                                                                                              (Valid
                                                                                               ;; def=FStar.FiniteSet.Base.fst(429,8-429,28); use=FStar.FiniteSet.Base.fst(479,2-479,21)
                                                                                               (FStar.FiniteSet.Base.insert_remove_fact
                                                                                                Dummy_value)))
                                                                                             ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(480,2-480,21)
                                                                                             (forall
                                                                                               ((@x30
                                                                                                 Term))
                                                                                              (! (implies
                                                                                                (and
                                                                                                 (HasType
                                                                                                  @x30
                                                                                                  Prims.unit)
                                                                                                 ;; def=FStar.FiniteSet.Base.fst(441,8-441,28); use=FStar.FiniteSet.Base.fst(480,2-480,21)
                                                                                                 (Valid
                                                                                                  ;; def=FStar.FiniteSet.Base.fst(441,8-441,28); use=FStar.FiniteSet.Base.fst(480,2-480,21)
                                                                                                  (FStar.FiniteSet.Base.remove_insert_fact
                                                                                                   Dummy_value)))
                                                                                                ;; def=Prims.fst(409,36-409,97); use=FStar.FiniteSet.Base.fst(481,2-481,31)
                                                                                                (forall
                                                                                                  ((@x31
                                                                                                    Term))
                                                                                                 (! (implies
                                                                                                   (and
                                                                                                    (HasType
                                                                                                     @x31
                                                                                                     Prims.unit)
                                                                                                    ;; def=FStar.FiniteSet.Base.fst(447,8-447,38); use=FStar.FiniteSet.Base.fst(481,2-481,31)
                                                                                                    (Valid
                                                                                                     ;; def=FStar.FiniteSet.Base.fst(447,8-447,38); use=FStar.FiniteSet.Base.fst(481,2-481,31)
                                                                                                     (FStar.FiniteSet.Base.set_as_list_cardinality_fact
                                                                                                      Dummy_value)))
                                                                                                   ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(481,2-481,31)
                                                                                                   (Valid
                                                                                                    ;; def=Prims.fst(409,83-409,96); use=FStar.FiniteSet.Base.fst(481,2-481,31)
                                                                                                    (ApplyTT
                                                                                                     @x1
                                                                                                     @x31)))
                                                                                                  :qid
                                                                                                   @query.32)))
                                                                                               :qid
                                                                                                @query.31)))
                                                                                            :qid
                                                                                             @query.30)))
                                                                                         :qid
                                                                                          @query.29)))
                                                                                      :qid @query.28)))
                                                                                   :qid @query.27)))
                                                                                :qid @query.26)))
                                                                             :qid @query.25)))
                                                                          :qid @query.24)))
                                                                       :qid @query.23)))
                                                                    :qid @query.22)))
                                                                 :qid @query.21)))
                                                              :qid @query.20)))
                                                           :qid @query.19)))
                                                        :qid @query.18)))
                                                     :qid @query.17)))
                                                  :qid @query.16)))
                                               :qid @query.15)))
                                            :qid @query.14)))
                                         :qid @query.13)))
                                      :qid @query.12)))
                                   :qid @query.11)))
                                :qid @query.10)))
                             :qid @query.9)))
                          :qid @query.8)))
                       :qid @query.7)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FiniteSet.Base.all_finite_set_facts_lemma, 1)
; STATUS: unsat
